/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Concrete.Jump.ShapedReads
public import CertiLean.Simulation.Concrete.Closure.ApplicationLet

/-!
# Calls of members with shaped parameters in bodies with join points

`JoinedCallee.shapedCallRunAt` takes the calls of the module through one premise `calls`, a
`CallsRefineAt good` of every typed call: a member whose claim holds only for arguments of given
constructor shapes (a body with an object `cases` on its parameter) does not give it. This module
gives the step of such a call as a `let` of the class `other` of that theorem.

* `JoinMemberLet program runtime projectionIds primitives good invariant directContext caller P`:
  a `let y := g x₁ … xₙ` of a function `g` of a call table other than the current one, with
  variable arguments of the parameter types and the result type of the declarations of `P` named
  `g`, such that every typed call of `g` on the values of the arguments keeps the caller's locals
  and, from a state with `invariant`, is a `FundefCallRunWith good good` of the Clight function of
  `g` (`runs`).
* `JoinMemberLet.stepRecursiveAt`: the step of such a `let`, in the form of the premise
  `otherStep` of `JoinedCallee.shapedCallRunAt`, for every entry premise `good` with the laws of
  the join route (`JoinLaws`): `LocatedRecursiveWith.presentCallLetAt_of_lowering` from the
  precondition `good ∧ invariant`, which the entry premise and the invariant of the located entry
  give, to the postcondition `good`.
* `ScalarPrefix.premisedReadStepOf`: the step of a scalar or `size_t` field read of
  `ScalarPrefix.readCheck` under one entry premise `good` that implies `ScalarHeapReady`.
* `JoinMemberCall`: such a `let` as the join route checks it, by a call table, a shape signature
  and the parameter claims of the members; its kernel check `JoinMemberCall.check` with
  `JoinMemberCall.check_sound`; `JoinMemberCall.joinMemberLetRuns`, a `JoinMemberLet` at every
  entry premise `good` and the heap-shape invariant, from the runs from `good` to `good` of the
  member calls of a call relation (`MemberCallsRunWith`, `MemberCallRunsWith.memberRuns`);
  `JoinMemberCall.joinMemberLetAt`, the same from member claims; and its instance
  `JoinMemberCall.joinMemberLet` at `ScalarHeapReady` and the calls of members `MemberCalls`.
* `JoinedCallee.memberRunsAt`: a callee as below runs its function from `pre` to `good` under
  every call relation `R` in the closed calls of `P` whose member calls run from `good` to `good`
  (`MemberCallsRunWith`), the runs that the call knot `MemberCallsRunWith.closedCall` takes.
* `JoinedCallee.memberRefinesAt`: its corollary at the closed calls: a callee whose body is a prefix
  of `let`s (`StepPrefix`, run under the entry premises `good :: extra`) before a body with join
  points, object `cases`, calls of links, field reads and calls of members of its module `P` refines
  its body from a caller premise `pre` to `good` at `P` (`MemberCallRefinesWith pre good`), for
  every entry premise `good` with the laws of the join route and every `pre` that implies `good` and
  `extra`; field reads in the join body need `good` to imply `ScalarHeapReady`. At the empty prefix
  and `pre := good` it is `MemberCallRefinesWith good good`, the form of its own member claims; and
  its instance `JoinedCallee.memberShapedRefines`, `ScalarShapedCallRefines` at `P` from
  `MemberCalls`.

Compiler IR → C refinement, for every program, runtime, primitive set, entry premise with the laws,
invariant, module and body.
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
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/--
The call `let`s of members whose claims ask for more than the entry premise: the full
application `y := g x₁ … xₙ` of a function of the call table `members` other than the current
one (`call`, `notCurrent`), with variable arguments of the parameter types of the declarations of
`P` named `g` and their result type, such that every typed call of `g` in `primitives` on the
values of the arguments keeps the caller's locals and, from a state with `invariant`, is a
`FundefCallRunWith good good` of the Clight function of `g` whose result has the type of a
declaration of `P` named `g` (`runs`).
-/
inductive JoinMemberLet (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (good : BlockAllocation → Runtime.State → Memory.State → Prop)
    (invariant : Runtime.State → Prop) (directContext : Direct.Context)
    (caller : Clight.Function) (P : List (Decl .impure)) : LetDecl .impure → Prop where
  | call {declaration : LetDecl .impure} {members : Name → Option Clight.Function}
      (call : CallLet program directContext caller members declaration)
      (notCurrent : (directContext.currentFunction == call.name) = false)
      (parameterTypes :
        CallParameterTypes.checkModule directContext P call.name call.arguments.toList = true)
      (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
      (resultType : CallResultType.checkModule P call.name declaration.type = true)
      (runs :
        ∀ values state finalState result,
          EvalArgs (Runtime.model primitives) state call.arguments.toList values →
          typedCalls P primitives.call call.name values state finalState result →
            (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
              (invariant state →
                FundefCallRunWith good good program runtime projectionIds
                  (.internal call.function) (call.function.parameters.map Prod.snd)
                  (ModuleResultTyped P call.name) values state finalState result)) :
      JoinMemberLet program runtime projectionIds primitives good invariant directContext caller P
        declaration

/--
**The step of a call `let` of a member with shaped parameters in a body with join points**, in
the form of the premise `otherStep` of `JoinedCallee.shapedCallRunAt` (and of the `stepRecursive`
premise of `JoinBodyReady.premisedRecursive` at `premises := [good]`): for every entry premise
`good` with the laws of the join route (`laws`) and every invariant, a `let` with `JoinMemberLet`
that keeps the invariant extends the simulation of its continuation at the entry premise `good`
under every join environment that extends `env` to the `let`, at every result relation, Clight
tail and lexical root. The entry premise and the invariant of the located entry give the
precondition `good ∧ invariant` of `LocatedRecursiveWith.presentCallLetAt_of_lowering`; the
argument setup keeps it (`JoinLaws.target`, the invariant reads the source state only), the run
of the member ends in `good` (`runs`), and the store of the result keeps `good`
(`JoinLaws.store`). The call is not a self tail call (`isTailCall_let_fap`). For every program,
body and primitive set.
-/
theorem JoinMemberLet.stepRecursiveAt
    {invariant : Runtime.State → Prop} {program : CheckedProgram}
    {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation returnContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {root : Option LexicalRoot} {P : List (Decl .impure)}
    {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (laws : JoinLaws projectionIds good) :
    ∀ ⦃declaration : LetDecl .impure⦄,
      JoinMemberLet program runtime projectionIds primitives good invariant directContext
          lowered.function P declaration →
      LetPreserves invariant primitives declaration →
      ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
        ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
        executionContinuation.callContinuation = returnContinuation →
        ∀ (clightTail : List Clight.Statement),
          (∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
            ∀ sourceResult : ExecResult (Runtime.model primitives),
              LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
                program runtime primitives projectionIds directContext lowered
                functionContinuation executionContinuation targetLocals rootAllocation
                sourceJoins sourceResult resultRelation next clightTail root
                (entryPremises := [good])) →
          ∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
            ∀ sourceResult : ExecResult (Runtime.model primitives),
              LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
                program runtime primitives projectionIds directContext lowered
                functionContinuation executionContinuation targetLocals rootAllocation
                sourceJoins sourceResult resultRelation (.let declaration next) clightTail root
                (entryPremises := [good]) := by
  intro declaration step preserves env next executionContinuation _ clightTail nextRecursive
    _ sourceExtends sourceResult
  cases step with
  | call call notCurrent parameterTypes variables resultType runs =>
      refine LocatedRecursiveWith.intro_entryPremise
        fun premises located entry typed holds extension preserved execution => ?_
      exact
        (LocatedRecursiveWith.presentCallLetAt_of_lowering
          (frame := some ⟨reserved, rootMemory, returnType⟩)
          (invariant := some invariant)
          (pre := fun allocation state memory => good allocation state memory ∧ invariant state)
          (post := good)
          (fun _ _ _ _ _ relation _ _ later _ preservation ready =>
            ⟨laws.target relation.runtime later preservation ready.1, ready.2⟩)
          (fun _ _ _ _ _ _ _ outcome _ _ ready => laws.store outcome ready)
          call.toCallLetTarget.toFundef.toPresent
          (fun values state finalState result evaluated called =>
            let ⟨reads, run⟩ := runs values state finalState result evaluated called
            ⟨reads, fun reserved allocation memory argumentValues caller callerLocals callerTemps
                continuation temporary relation ready =>
              run ready.2 reserved allocation memory argumentValues caller callerLocals
                callerTemps continuation temporary relation ready.1⟩)
          (isTailCall_let_fap call.value_eq notCurrent)
          (CallParameterTypes.of_checkModule parameterTypes)
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
            exact ⟨_, _, call.toFundef.lowering_setup destination argumentsEmission
              argumentsLength argumentsLowering fresh⟩)
          (fun _ _ _ result _ => CallResultType.of_checkModule resultType result)
          preserves
          (nextRecursive sourceExtends sourceResult)
          ).elim_entryPremise premises located ⟨entry, holds⟩ typed holds extension preserved
            execution


/--
**A field read under one entry premise that implies `ScalarHeapReady`**, in the form of the
`stepRecursive` premise of `JoinBodyReady.premisedRecursive` at the projection identifiers of the
generated-main inline header and the entry premises `[good]`: for an entry premise `good` that
survives the `let` assignments (`keeps`) and implies `ScalarHeapReady` (`scalar`), a `let` that
`ScalarPrefix.readCheck` accepts extends the simulation of its continuation:
`ScalarPrefix.premisedReadStep` at the entry premises `[good, ScalarHeapReady]`, from the
continuation's simulation under `[good]` (`LocatedRecursiveWith.append_entryPremises`), back to
`[good]` (`LocatedRecursiveWith.of_entryPremises_imp` at `scalar`). For every program and body.
-/
theorem ScalarPrefix.premisedReadStepOf
    {reserved : Block → Prop} {rootMemory : Memory.State} {returnType : Expr}
    {invariant : Runtime.State → Prop} {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation returnContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (littleEndian : primitives.byteOrder = .little)
    (keeps : KeepsLetAssign good)
    (scalar : ∀ allocation state memory, good allocation state memory →
      ScalarHeapReady allocation state memory) :
    ∀ ⦃declaration : LetDecl .impure⦄, ScalarPrefix.readCheck declaration = true →
      LetPreserves invariant primitives declaration →
      ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
        ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
        executionContinuation.callContinuation = returnContinuation →
        ∀ (clightTail : List Clight.Statement),
          (∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
            ∀ sourceResult : ExecResult (Runtime.model primitives),
              LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
                program runtime primitives Program.GeneratedMainInlineHeader.identifiers.projection
                directContext lowered functionContinuation executionContinuation targetLocals
                rootAllocation sourceJoins sourceResult resultRelation next clightTail root
                (entryPremises := [good])) →
          ∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
            ∀ sourceResult : ExecResult (Runtime.model primitives),
              LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
                program runtime primitives Program.GeneratedMainInlineHeader.identifiers.projection
                directContext lowered functionContinuation executionContinuation targetLocals
                rootAllocation sourceJoins sourceResult resultRelation (.let declaration next)
                clightTail root (entryPremises := [good]) :=
  fun _ checked preserves _ _ _ same clightTail nextRecursive _ sourceExtends sourceResult =>
    LocatedRecursiveWith.of_entryPremises_imp
      (fun allocation state memory held premise member => by
        have first := held good (List.mem_singleton_self _)
        rcases List.mem_cons.mp member with rfl | member
        · exact first
        · rcases List.mem_singleton.mp member with rfl
          exact scalar _ _ _ first)
      (ScalarPrefix.premisedReadStep (premises := [good, ScalarHeapReady]) certificate
        composites_eq getters functionNames compatibility littleEndian
        (List.mem_cons_of_mem _ (List.mem_singleton_self _))
        (fun premise member => by
          rcases List.mem_cons.mp member with rfl | member
          · exact keeps
          · rcases List.mem_singleton.mp member with rfl
            exact ScalarHeapReady.keepsLetAssign)
        checked preserves same clightTail
        (fun _ nextExtends nextResult =>
          (nextRecursive nextExtends nextResult).append_entryPremises [ScalarHeapReady])
        sourceExtends sourceResult)

/--
The call `let`s of members that the join route checks: the full application `y := g x₁ … xₙ` of a
function of the call table `members` other than the current one (`call`, `notCurrent`), with
variable arguments of the parameter types of the declarations of `P` named `g` and their result
type, whose arguments fit the parameter shapes `signature.locals g` from `shapes`
(`callArgumentsFit`) and need no parameter claims of `memberClaims g` (`argumentsClaimed` from no
claims). `JoinMemberCall.joinMemberLet` makes it a `JoinMemberLet` from the calls of members
`MemberCalls`.
-/
inductive JoinMemberCall (program : CheckedProgram) (directContext : Direct.Context)
    (caller : Clight.Function) (P : List (Decl .impure))
    (members : Name → Option Clight.Function) (signature : ShapeSignature)
    (shapes : ShapeContext) (memberClaims : Name → ClaimContext) :
    LetDecl .impure → Prop where
  | call {declaration : LetDecl .impure}
      (call : CallLet program directContext caller members declaration)
      (notCurrent : (directContext.currentFunction == call.name) = false)
      (parameterTypes :
        CallParameterTypes.checkModule directContext P call.name call.arguments.toList = true)
      (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
      (resultType : CallResultType.checkModule P call.name declaration.type = true)
      (fit : callArgumentsFit P signature shapes call.name call.arguments.toList = true)
      (claimed :
        ∀ d ∈ P, d.name = call.name →
          argumentsClaimed (fun _ => []) (memberClaims call.name) d.params.toList
            call.arguments.toList = true) :
      JoinMemberCall program directContext caller P members signature shapes memberClaims
        declaration

/-- A call `let` of a member is a full application of a function other than the current one. -/
theorem JoinMemberCall.fap {program : CheckedProgram} {directContext : Direct.Context}
    {caller : Clight.Function} {P : List (Decl .impure)}
    {members : Name → Option Clight.Function} {signature : ShapeSignature}
    {shapes : ShapeContext} {memberClaims : Name → ClaimContext} {declaration : LetDecl .impure}
    (step :
      JoinMemberCall program directContext caller P members signature shapes memberClaims
        declaration) :
    ∃ name arguments, declaration.value = .fap name arguments ∧
      name ≠ directContext.currentFunction := by
  cases step with
  | call call notCurrent =>
      exact ⟨_, _, call.value_eq, fun same => beq_eq_false_iff_ne.mp notCurrent same.symm⟩

/-- The check of a call `let` of a member in the function `caller` under the emitter context
`directContext`, which the kernel evaluates: the value is the full application `g x₁ … xₙ` of a
name other than the current function that the emitter's function table calls as an ordinary
global, its arguments fit the parameter shapes `signature.locals g` of the declarations of `P`
named `g` from `shapes` (`callArgumentsFit`) and need no parameter claims of `memberClaims g` from
no claims (`argumentsClaimed`), and `BodyModule.checkCallAt` accepts the `let` at the first target
of `module` with that name. The current function is compared by UTF-8 bytes
(`Utf8.Name.bytesEq`). -/
def JoinMemberCall.check {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {primitives : Runtime.Primitives} {members : Name → Option Clight.Function}
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program members) (P : List (Decl .impure))
    (directContext : Direct.Context) (caller : Clight.Function) (signature : ShapeSignature)
    (shapes : ShapeContext) (memberClaims : Name → ClaimContext) (declaration : LetDecl .impure) :
    Bool :=
  match declaration.value with
  | .fap name arguments =>
      !Utf8.Name.bytesEq directContext.currentFunction name &&
        (match Direct.requireFunction directContext name with
          | .ok info => (info.callMode matches .ordinary)
          | .error _ => false) &&
        callArgumentsFit P signature shapes name arguments.toList &&
        P.all (fun d =>
          d.name != name ||
            argumentsClaimed (fun _ => []) (memberClaims name) d.params.toList
              arguments.toList) &&
        match module.targets.findIdx? fun target => Utf8.Name.bytesEq target.name name with
        | some index =>
            module.checkCallAt profile P directContext caller index declaration
              (.return declaration.fvarId)
        | none => false
  | _ => false

/-- `JoinMemberCall.check` is sound: a `let` that it accepts is a `JoinMemberCall` over the call
table of the module. For every profile, module, declaration list, caller, shape signature, shape
context, parameter claims and `let`. -/
theorem JoinMemberCall.check_sound {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {primitives : Runtime.Primitives} {members : Name → Option Clight.Function}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program members} {P : List (Decl .impure)}
    {directContext : Direct.Context} {caller : Clight.Function} {signature : ShapeSignature}
    {shapes : ShapeContext} {memberClaims : Name → ClaimContext} {declaration : LetDecl .impure}
    (checked :
      JoinMemberCall.check profile module P directContext caller signature shapes memberClaims
          declaration =
        true) :
    JoinMemberCall program directContext caller P members signature shapes memberClaims
      declaration := by
  unfold JoinMemberCall.check at checked
  split at checked
  · rename_i name arguments valueShape
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at checked
    obtain ⟨⟨⟨⟨different, mode⟩, fit⟩, claimed⟩, found⟩ := checked
    simp only [Bool.not_eq_true'] at different
    split at found
    · refine BodyModule.checkCallAt_elim found
        (fun call parameterTypes variables resultType => ?_) (fun call _ _ _ _ => ?_)
      · obtain ⟨same, sameArguments⟩ := LetValue.fap.inj (call.value_eq.symm.trans valueShape)
        subst same
        subst sameArguments
        refine .call call ?_ parameterTypes variables resultType fit fun d member named => ?_
        · exact beq_eq_false_iff_ne.mpr fun same =>
            Bool.false_ne_true (different.symm.trans (Utf8.Name.bytesEq_iff.mpr same))
        · have holds := List.all_eq_true.mp claimed d member
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at holds
          exact holds.resolve_left (not_not_intro named)
      · have same : call.name = name :=
          (LetValue.fap.inj (call.value_eq.symm.trans valueShape)).1
        rw [← same, call.infoRequired] at mode
        simp [call.callMode] at mode
    · cases found
  · cases checked

/--
**A checked call `let` of a member is a `JoinMemberLet` from the runs of the member calls.** Let
`primitives` be `base` with the partial applications at the arities of the module `P`
(`primitives_eq`), let no call of `base` answer a name of the call table `table`
(`notPrimitive`), let the call relation `R` be in the closed calls of `P` over `primitives`
(`closed`), and let the calls in `R` of the names that `table` maps have the runs from `good` to
`good` of `MemberCallsRunWith` (`runs`). A `let` with `JoinMemberCall` over `table`, `signature`
and `memberClaims` is a `JoinMemberLet` at the primitives with the calls `R`, the entry premise
`good` and the invariant `HeapInvariant shapes`: its `runs` is `MemberCallRunsWith.memberRuns`,
from the field invariant without claims, which the heap-shape invariant is. The runs may come from
the member claims (`JoinMemberCall.joinMemberLetAt`) or from the call knot of the members, whose
members may call themselves. For every program, module, primitive set, entry premise, call table,
shape context, call relation and `let`.
-/
theorem JoinMemberCall.joinMemberLetRuns {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {primitives base : Runtime.Primitives}
    (primitives_eq : primitives = base.withPartialApply (GlobalInfo.ofDecls P))
    {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    {table : Name → Option Clight.Function} {signature : ShapeSignature}
    {memberClaims : Name → ClaimContext}
    (notPrimitive :
      ∀ name function, table name = some function →
        ∀ values state finalState result, ¬ base.call name values state finalState result)
    {directContext : Direct.Context} {caller : Clight.Function} {shapes : ShapeContext}
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (runs : MemberCallsRunWith good good program runtime projectionIds P table signature
      memberClaims R)
    {declaration : LetDecl .impure}
    (step :
      JoinMemberCall program directContext caller P table signature shapes memberClaims
        declaration) :
    JoinMemberLet program runtime projectionIds { primitives with call := R } good
      (HeapInvariant shapes) directContext caller P declaration := by
  subst primitives_eq
  cases step with
  | call call notCurrent parameterTypes variables resultType fit claimed =>
      exact .call call notCurrent parameterTypes variables resultType
        fun values state finalState result evaluated typedCall =>
          (MemberCallRunsWith.memberRuns (notPrimitive _ _ call.functionLookup) closed
              (runs _ _ call.functionLookup) fit claimed values state finalState result
              (Source.evalArgs_withCall
                (rt := Runtime.model
                  { base.withPartialApply (GlobalInfo.ofDecls P) with call := R })
                (c := (base.withPartialApply (GlobalInfo.ofDecls P)).call) evaluated)
              typedCall).imp id
            fun run invariant => run ⟨invariant, by intro _ _ _ _ _ member; exact nomatch member⟩

/--
**A checked call `let` of a member is a `JoinMemberLet` at the entry premise of the member claims
and the heap-shape invariant.** Let `primitives` be `base` with the partial applications at the
arities of the module `P` (`primitives_eq`), let no call of `base` answer a name of the call table
`table` (`notPrimitive`), let every declaration of `P` with a name that `table` maps to a function
have a body that the function refines from `good` to `good`, from the parameter shapes
`signature.locals` and the parameter claims `memberClaims` of its name (`refines`,
`MemberCallRefinesWith good good`), and let the call relation `R` be in the closed calls of `P`
over `primitives` (`closed`). A `let` with `JoinMemberCall` over `table`, `signature` and
`memberClaims` is a `JoinMemberLet` at the primitives with the calls `R`, the entry premise `good`
and the invariant `HeapInvariant shapes`: `JoinMemberCall.joinMemberLetRuns` at the runs of the
calls `R` from the member claims (`MemberCallRunsWith.ofClaims`). For every program, module,
primitive set, entry premise, call table, shape context, call relation and `let`.
-/
theorem JoinMemberCall.joinMemberLetAt {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives base : Runtime.Primitives}
    (primitives_eq : primitives = base.withPartialApply (GlobalInfo.ofDecls P))
    {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    {table : Name → Option Clight.Function} {signature : ShapeSignature}
    {memberClaims : Name → ClaimContext}
    (notPrimitive :
      ∀ name function, table name = some function →
        ∀ values state finalState result, ¬ base.call name values state finalState result)
    (refines :
      ∀ name function, table name = some function → ∀ d ∈ P, d.name = name →
        ∃ body, d.value = .code body ∧
          MemberCallRefinesWith good good program runtime projectionIds base
            (signature.locals name) (memberClaims name) P function d body)
    {directContext : Direct.Context} {caller : Clight.Function} {shapes : ShapeContext}
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    {declaration : LetDecl .impure}
    (step :
      JoinMemberCall program directContext caller P table signature shapes memberClaims
        declaration) :
    JoinMemberLet program runtime projectionIds { primitives with call := R } good
      (HeapInvariant shapes) directContext caller P declaration := by
  subst primitives_eq
  exact JoinMemberCall.joinMemberLetRuns rfl notPrimitive closed
    (fun name function mapped values state finalState result typed shaped claimed below call =>
      MemberCallRunsWith.ofClaims (notPrimitive name function mapped)
        (refines name function mapped) values state finalState result typed shaped claimed below
        (closed _ _ _ _ _ call))
    step

/--
**A checked call `let` of a member is a `JoinMemberLet` at `ScalarHeapReady` and the heap-shape
invariant.** Let `members` be calls of members of the module `P` over `primitives` without claims
(`MemberCalls … (fun _ => []) false`), and let the call relation `R` be in the closed calls of `P`
over `primitives` (`closed`). A `let` with `JoinMemberCall` over the call table, the shape
signature and the parameter claims of `members` is a `JoinMemberLet` at the primitives with the
calls `R`, the entry premise `ScalarHeapReady` and the invariant `HeapInvariant shapes`:
`JoinMemberCall.joinMemberLetAt` at the member claims of `members`, from and to `ScalarHeapReady`
(`ScalarCallReady false` and `scalarMemberPost false`). For every program, module, primitive set,
shape context, call relation and `let`.
-/
theorem JoinMemberCall.joinMemberLet {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {directContext : Direct.Context}
    {caller : Clight.Function} {shapes : ShapeContext}
    (members : MemberCalls program runtime projectionIds P primitives (fun _ => []) false)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    {declaration : LetDecl .impure}
    (step :
      JoinMemberCall program directContext caller P members.table members.signature shapes
        members.memberClaims declaration) :
    JoinMemberLet program runtime projectionIds { primitives with call := R } ScalarHeapReady
      (HeapInvariant shapes) directContext caller P declaration :=
  JoinMemberCall.joinMemberLetAt (good := ScalarHeapReady) members.primitives_eq
    members.notPrimitive members.refines closed step

/--
**A callee with a prefix of `let`s before a body with join points, object `cases`, calls of
links, calls of members and field reads runs its function under any call relation in the closed
calls of its module whose member calls run (compiler IR → C refinement).** Let `callee`, `good`, `laws`,
`primitives_eq`, `notPrimitive`, `letSound`, `checked`, the prefix (`spine`, `stepRecursive`), `pre`
(`preGood`, `entryExtra`) be as in `JoinedCallee.memberRefinesAt`, now in the model of a call
relation `R` in the closed calls of `P` over `primitives` with the partial applications at the
arities of `P` (`closed`). Let the calls of `R` be shaped under `signature` (`callsShaped`) and
refine over `functions` under `good` (`refined`), and let every typed call in `R` of a name that
`table` maps to a function, on arguments with the parameter shapes and claims of its
declarations, from a heap below its allocation frontier, run that function from `good` to `good`
(`runs`, `MemberCallsRunWith good good`). Then every run under the calls `R` of the body of the
callee, on arguments with its parameter types, shapes `shapes` and claims `claims`, from a heap
below its allocation frontier, is a `FundefCallRunWith` from `pre` to `good` of its Clight
function: `JoinedCallee.shapedCallRunAt` at `R`, with the member calls
`JoinMemberCall.joinMemberLetRuns`. These are the runs that the call knot
`MemberCallsRunWith.closedCall` takes from each mapped member, so members may call themselves and
each other. For every program, runtime with the object-tag layer, primitive set, module, call
relation, entry premise with those laws, caller premise, call table, member claims, `let` check,
step predicate, shape context, claim context and body with such a prefix.
-/
theorem JoinedCallee.memberRunsAt {program : CheckedProgram}
    {runtime : Runtime.Interface} (callee : JoinedCallee program runtime)
    {primitives : Runtime.Primitives} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {shapes : ShapeContext} {letCheck : LetDecl .impure → Bool}
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {functionDeclaration : Decl .impure}
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration
        callee.directContext callee.lowered.function)
    (header : Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection callee.directContext
        callee.lowered .stop (some ⟨callee.declaration.params.toList, callee.code⟩))
    (compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration callee.directContext)
    (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement primitives)
    (layer : ObjectTagLayer program runtime)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    (littleEndian : primitives.byteOrder = .little)
    {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    (laws : JoinLaws Program.GeneratedMainInlineHeader.identifiers.projection good)
    {base : Runtime.Primitives}
    (primitives_eq :
      primitives.withPartialApply (GlobalInfo.ofDecls P) =
        base.withPartialApply (GlobalInfo.ofDecls P))
    {signature : ShapeSignature}
    {R : Source.CallRel (Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall
          (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P))) P
          (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (callsShaped : CallsShaped P signature R)
    {table : Name → Option Clight.Function} {memberClaims : Name → ClaimContext}
    (notPrimitive :
      ∀ name function, table name = some function →
        ∀ values state finalState result, ¬ base.call name values state finalState result)
    (runs :
      MemberCallsRunWith good good program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection P table signature memberClaims R)
    (letSound :
      ∀ declaration, letCheck declaration = true →
        JoinCallStep program (primitives.withPartialApply (GlobalInfo.ofDecls P))
            callee.directContext callee.lowered.function functions P declaration ∨
          JoinDataStep program Program.GeneratedMainInlineHeader.identifiers.projection
              declaration ∨
            (ScalarPrefix.readCheck declaration = true ∧
                ∀ allocation state memory, good allocation state memory →
                  ScalarHeapReady allocation state memory) ∨
              JoinMemberCall program callee.directContext callee.lowered.function P table
                signature shapes memberClaims declaration)
    (refined :
      CallsRefineAt good program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection P functions R)
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {step : LetDecl .impure → Prop} {rest : Code .impure}
    (checked :
      JoinBodyReady.checkWith
          (fun declaration => declaration.params.toList.all fun parameter =>
            (shapes parameter.fvarId).isNone)
          (fun declaration =>
            letShapedWith P signature shapes true declaration.fvarId declaration.value)
          (constructorShaped shapes) callee.directContext callee.declaration.type
          (fun _ => false) letCheck [] rest =
        true)
    (claims : ClaimContext)
    (stepRecursive :
      ∀ {reserved : Block → Prop} {rootMemory : Memory.State}
        {functionContinuation returnContinuation :
          ClightSemantics.Continuation (clightModel program runtime)}
        {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {rootAllocation : BlockAllocation}
        {resultRelation :
          ExecResult (Runtime.model
              { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := R }) →
            ClightSemantics.State (clightModel program runtime) → Prop}
        ⦃declaration : LetDecl .impure⦄, step declaration →
        LetPreserves (HeapInvariant shapes)
          { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := R } declaration →
        ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
          ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
          executionContinuation.callContinuation = returnContinuation →
          ∀ (clightTail : List Clight.Statement),
            (∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
              ∀ sourceResult : ExecResult (Runtime.model
                  { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := R }),
                LocatedRecursiveWith (some ⟨reserved, rootMemory, callee.declaration.type⟩)
                  (some (HeapInvariant shapes)) program runtime
                  { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := R }
                  Program.GeneratedMainInlineHeader.identifiers.projection callee.directContext
                  callee.lowered functionContinuation executionContinuation targetLocals
                  rootAllocation sourceJoins sourceResult resultRelation next clightTail
                  (some ⟨callee.declaration.params.toList, callee.code⟩)
                  (entryPremises := good :: extra)) →
            ∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
              ∀ sourceResult : ExecResult (Runtime.model
                  { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := R }),
                LocatedRecursiveWith (some ⟨reserved, rootMemory, callee.declaration.type⟩)
                  (some (HeapInvariant shapes)) program runtime
                  { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := R }
                  Program.GeneratedMainInlineHeader.identifiers.projection callee.directContext
                  callee.lowered functionContinuation executionContinuation targetLocals
                  rootAllocation sourceJoins sourceResult resultRelation (.let declaration next)
                  clightTail (some ⟨callee.declaration.params.toList, callee.code⟩)
                  (entryPremises := good :: extra))
    (spine :
      StepPrefix (HeapInvariant shapes)
        { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := R } step callee.code
        rest)
    {pre : BlockAllocation → Runtime.State → Memory.State → Prop}
    (preGood :
      ∀ allocation sourceState memory, pre allocation sourceState memory →
        good allocation sourceState memory)
    (entryExtra :
      ∀ premise ∈ extra, ∀ (arguments : List Runtime.Value) (state entryState : Runtime.State),
        bindParams
            (Runtime.model
              { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := R })
            callee.declaration.params.toList arguments (Source.Model.enter state) =
          some entryState →
        ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
          ⦃memory laterMemory : Memory.State⦄,
          AllocationStateRelation Program.GeneratedMainInlineHeader.identifiers.projection
              reserved allocation state memory →
            pre allocation state memory → allocation.Extends laterAllocation →
            memory.PreservesExistingBlocks laterMemory →
            premise laterAllocation entryState laterMemory) :
    ∀ (arguments : List Runtime.Value) (state entryState bodyState : Runtime.State)
      (result : Runtime.Value),
      ParametersTyped callee.declaration.params.toList arguments →
      ParametersShaped shapes state.heap callee.declaration.params.toList arguments →
      ParametersClaimed claims state.heap callee.declaration.params.toList arguments →
      state.HeapBelowNext →
      bindParams (Runtime.model { primitives.withPartialApply (GlobalInfo.ofDecls P) with
          call := R }) callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState →
      Exec (Runtime.model { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := R })
          JoinEnv.empty entryState callee.code (.returned result bodyState) →
      FundefCallRunWith pre good program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection (.internal callee.lowered.function)
        (callee.lowered.function.parameters.map Prod.snd)
        (GeneratedValueType · callee.declaration.type) arguments state
        (Source.Model.leave state bodyState) result :=
  fun _ _ _ _ _ typedArguments shaped _ below bound execution =>
    callee.shapedCallRunAt
      (primitives := primitives.withPartialApply (GlobalInfo.ofDecls P)) (P := P)
      argumentsEnvironment header literalHeader structural compatibility literalEnvironment
      literalRefinement ⟨boxing.box, boxing.unbox⟩ layer functionNames laws
      closed refined callsShaped
      (fun extra => extra.elim
        (fun read => ScalarPrefix.premisedReadStepOf
          (primitives := { primitives.withPartialApply (GlobalInfo.ofDecls P) with
            call := R })
          certificate composites_eq getters functionNames compatibility littleEndian
          laws.letAssign read.2 read.1)
        fun member => JoinMemberLet.stepRecursiveAt laws
          (member.joinMemberLetRuns primitives_eq notPrimitive closed runs))
      letSound checked bound
      (SourceStateTyped.of_bindParams callee.parameterTypes typedArguments
        (SourceStateTyped.enter _ _) bound)
      (HeapInvariant.bindParams_enter shaped below bound) execution @stepRecursive spine preGood
      fun premise member => entryExtra premise member _ _ _ bound

/--
**A callee with a prefix of `let`s before a body with join points, object `cases`, calls of
links, calls of members and field reads refines in the model of the closed calls of its module
from a caller premise to its entry premise (compiler IR → C refinement).** Let `callee` be a callee as in
`JoinedCallee.scalarHeapShapedRefines`, now for a module `P`, and let `good` be an entry premise
with the laws of the join route (`laws`). Let `primitives` with the partial applications at the
arities of `P` be `base` with them (`primitives_eq`), let the closed calls of `P` be shaped under
`signature` (`callsShaped`), let no call of `base` answer a name of the call table `table`
(`notPrimitive`), and let every declaration of `P` with a name that `table` maps to a function
have a body that the function refines from `good` to `good` from the parameter shapes
`signature.locals` and the parameter claims `memberClaims` of its name (`memberRefines`). Let the
body be `rest` after a prefix of `let`s with the step predicate `step` that keep `HeapInvariant
shapes` (`spine`), each with a step simulation under the entry premises `good :: extra`
(`stepRecursive`). Let every `let` of `rest` that `letCheck` accepts be a call `let` of `P` over
`functions` (`JoinCallStep`), a projection or unbox `let` (`JoinDataStep`), a field read of
`ScalarPrefix.readCheck` where `good` implies `ScalarHeapReady`, or a call `let` of a member over
`table` (`JoinMemberCall`, `letSound`); a body without field reads after its prefix thus needs no
`ScalarHeapReady` in `good`. Let the closed calls of `P` over `primitives` refine over `functions`
under `good` (`refined`; the names of the members need not be names of `functions`). When
`JoinBodyReady.checkWith` accepts `rest` with the heap-shape tests of `shapes` at `signature` and
the `let` check `letCheck` (`checked`), the Clight function of the callee refines its body from
`pre` to `good` at the module `P` and every claim context `claims` (`MemberCallRefinesWith pre
good`), for every caller premise `pre` that implies `good` (`preGood`) and gives the premises
`extra` at the binding of the parameters (`entryExtra`): `JoinedCallee.memberRunsAt` at the
closed calls of `P`, whose member calls run by `MemberCallRunsWith.ofClaims`. At the
empty prefix, no further premises and `pre := good` it is `MemberCallRefinesWith good good`, the
form of the member claims, so that the members of a module compose. For every program, runtime
with the object-tag layer, primitive set, module, entry premise with those laws, caller premise,
call table, member claims, `let` check, step predicate, shape context, claim context and body with
such a prefix.
-/
theorem JoinedCallee.memberRefinesAt {program : CheckedProgram}
    {runtime : Runtime.Interface} (callee : JoinedCallee program runtime)
    {primitives : Runtime.Primitives} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {shapes : ShapeContext} {letCheck : LetDecl .impure → Bool}
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {functionDeclaration : Decl .impure}
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration
        callee.directContext callee.lowered.function)
    (header : Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection callee.directContext
        callee.lowered .stop (some ⟨callee.declaration.params.toList, callee.code⟩))
    (compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration callee.directContext)
    (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement primitives)
    (layer : ObjectTagLayer program runtime)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    (littleEndian : primitives.byteOrder = .little)
    {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    (laws : JoinLaws Program.GeneratedMainInlineHeader.identifiers.projection good)
    {base : Runtime.Primitives}
    (primitives_eq :
      primitives.withPartialApply (GlobalInfo.ofDecls P) =
        base.withPartialApply (GlobalInfo.ofDecls P))
    {signature : ShapeSignature}
    (callsShaped :
      CallsShaped P signature
        (Source.closedCall
          (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P))) P
          (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
          Source.Model.leave))
    {table : Name → Option Clight.Function} {memberClaims : Name → ClaimContext}
    (notPrimitive :
      ∀ name function, table name = some function →
        ∀ values state finalState result, ¬ base.call name values state finalState result)
    (memberRefines :
      ∀ name function, table name = some function → ∀ d ∈ P, d.name = name →
        ∃ body, d.value = .code body ∧
          MemberCallRefinesWith good good program runtime
            Program.GeneratedMainInlineHeader.identifiers.projection base
            (signature.locals name) (memberClaims name) P function d body)
    (letSound :
      ∀ declaration, letCheck declaration = true →
        JoinCallStep program (primitives.withPartialApply (GlobalInfo.ofDecls P))
            callee.directContext callee.lowered.function functions P declaration ∨
          JoinDataStep program Program.GeneratedMainInlineHeader.identifiers.projection
              declaration ∨
            (ScalarPrefix.readCheck declaration = true ∧
                ∀ allocation state memory, good allocation state memory →
                  ScalarHeapReady allocation state memory) ∨
              JoinMemberCall program callee.directContext callee.lowered.function P table
                signature shapes memberClaims declaration)
    (refined :
      CallsRefineAt good program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection P functions
        (primitives.closeCalls P).call)
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {step : LetDecl .impure → Prop} {rest : Code .impure}
    (checked :
      JoinBodyReady.checkWith
          (fun declaration => declaration.params.toList.all fun parameter =>
            (shapes parameter.fvarId).isNone)
          (fun declaration =>
            letShapedWith P signature shapes true declaration.fvarId declaration.value)
          (constructorShaped shapes) callee.directContext callee.declaration.type
          (fun _ => false) letCheck [] rest =
        true)
    (claims : ClaimContext)
    (stepRecursive :
      ∀ {reserved : Block → Prop} {rootMemory : Memory.State}
        {functionContinuation returnContinuation :
          ClightSemantics.Continuation (clightModel program runtime)}
        {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {rootAllocation : BlockAllocation}
        {resultRelation :
          ExecResult (Runtime.model (primitives.closeCalls P)) →
            ClightSemantics.State (clightModel program runtime) → Prop}
        ⦃declaration : LetDecl .impure⦄, step declaration →
        LetPreserves (HeapInvariant shapes) (primitives.closeCalls P) declaration →
        ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
          ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄,
          executionContinuation.callContinuation = returnContinuation →
          ∀ (clightTail : List Clight.Statement),
            (∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
              ∀ sourceResult : ExecResult (Runtime.model (primitives.closeCalls P)),
                LocatedRecursiveWith (some ⟨reserved, rootMemory, callee.declaration.type⟩)
                  (some (HeapInvariant shapes)) program runtime (primitives.closeCalls P)
                  Program.GeneratedMainInlineHeader.identifiers.projection callee.directContext
                  callee.lowered functionContinuation executionContinuation targetLocals
                  rootAllocation sourceJoins sourceResult resultRelation next clightTail
                  (some ⟨callee.declaration.params.toList, callee.code⟩)
                  (entryPremises := good :: extra)) →
            ∀ ⦃sourceJoins : JoinEnv⦄, JoinEnv.Extends sourceJoins env →
              ∀ sourceResult : ExecResult (Runtime.model (primitives.closeCalls P)),
                LocatedRecursiveWith (some ⟨reserved, rootMemory, callee.declaration.type⟩)
                  (some (HeapInvariant shapes)) program runtime (primitives.closeCalls P)
                  Program.GeneratedMainInlineHeader.identifiers.projection callee.directContext
                  callee.lowered functionContinuation executionContinuation targetLocals
                  rootAllocation sourceJoins sourceResult resultRelation (.let declaration next)
                  clightTail (some ⟨callee.declaration.params.toList, callee.code⟩)
                  (entryPremises := good :: extra))
    (spine : StepPrefix (HeapInvariant shapes) (primitives.closeCalls P) step callee.code rest)
    {pre : BlockAllocation → Runtime.State → Memory.State → Prop}
    (preGood :
      ∀ allocation sourceState memory, pre allocation sourceState memory →
        good allocation sourceState memory)
    (entryExtra :
      ∀ premise ∈ extra, ∀ (arguments : List Runtime.Value) (state entryState : Runtime.State),
        bindParams (Runtime.model (primitives.closeCalls P)) callee.declaration.params.toList
            arguments (Source.Model.enter state) = some entryState →
        ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
          ⦃memory laterMemory : Memory.State⦄,
          AllocationStateRelation Program.GeneratedMainInlineHeader.identifiers.projection
              reserved allocation state memory →
            pre allocation state memory → allocation.Extends laterAllocation →
            memory.PreservesExistingBlocks laterMemory →
            premise laterAllocation entryState laterMemory) :
    MemberCallRefinesWith pre good program runtime
      Program.GeneratedMainInlineHeader.identifiers.projection primitives shapes claims P
      callee.lowered.function callee.declaration callee.code :=
  have runs :
      ∀ q, q = base.withPartialApply (GlobalInfo.ofDecls P) →
        MemberCallsRunWith good good program runtime
          Program.GeneratedMainInlineHeader.identifiers.projection P table signature
          memberClaims
          (Source.closedCall (rt := Runtime.model q) P q.call Source.Model.enter
            Source.Model.leave) := by
    rintro q rfl
    exact fun name function mapped =>
      MemberCallRunsWith.ofClaims (notPrimitive name function mapped)
        (memberRefines name function mapped)
  callee.memberRunsAt argumentsEnvironment header literalHeader structural compatibility
    literalEnvironment literalRefinement boxing layer certificate composites_eq getters
    functionNames littleEndian laws primitives_eq (R := (primitives.closeCalls P).call)
    (fun _ _ _ _ _ call => call) callsShaped notPrimitive (runs _ primitives_eq) letSound refined
    checked claims @stepRecursive spine preGood entryExtra

/--
**A callee with join points, object `cases`, calls of links, calls of members and field reads
refines in the model of the closed calls of its module (compiler IR → C refinement).** Let `callee` be a
callee as in `JoinedCallee.scalarHeapShapedRefines`, now for a module `P`: let `members` be calls
of members of `P` over `primitives` with the partial applications at the arities of `P`, without
claims (`MemberCalls … (fun _ => []) false`), and let every `let` that `letCheck` accepts be a
call `let` of `P` over `functions` (`JoinCallStep`), a projection or unbox `let`
(`JoinDataStep`), a field read of `ScalarPrefix.readCheck` or a call `let` of a member over the
call table of `members` (`JoinMemberCall`, `letSound`). Let the closed calls of `P` over
`primitives` refine over `functions` under `ScalarHeapReady` (`refined`). When
`JoinBodyReady.checkWith` accepts the body with the heap-shape tests of `shapes` at the shape
signature of `members` and the `let` check `letCheck` (`checked`), the callee has
`ScalarShapedCallRefines` of `callee.lowered.function` over `primitives` at the module `P` and
every claim context `claims`: `JoinedCallee.memberRefinesAt` at `ScalarHeapReady` with
`ScalarHeapReady.joinLaws` and the member claims of `members`, without the final
`ScalarHeapReady` (`ClightCallRunAt.readyCallRun`). For every program, runtime with the
object-tag layer, primitive set, module, calls of members, `let` check, shape context, claim
context and body.
-/
theorem JoinedCallee.memberShapedRefines {program : CheckedProgram}
    {runtime : Runtime.Interface} (callee : JoinedCallee program runtime)
    {primitives : Runtime.Primitives} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {shapes : ShapeContext} {letCheck : LetDecl .impure → Bool}
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {functionDeclaration : Decl .impure}
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration
        callee.directContext callee.lowered.function)
    (header : Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection callee.directContext
        callee.lowered .stop (some ⟨callee.declaration.params.toList, callee.code⟩))
    (compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration callee.directContext)
    (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement primitives)
    (layer : ObjectTagLayer program runtime)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    (littleEndian : primitives.byteOrder = .little)
    (members :
      MemberCalls program runtime Program.GeneratedMainInlineHeader.identifiers.projection P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) (fun _ => []) false)
    (letSound :
      ∀ declaration, letCheck declaration = true →
        JoinCallStep program (primitives.withPartialApply (GlobalInfo.ofDecls P))
            callee.directContext callee.lowered.function functions P declaration ∨
          JoinDataStep program Program.GeneratedMainInlineHeader.identifiers.projection
              declaration ∨
            ScalarPrefix.readCheck declaration = true ∨
              JoinMemberCall program callee.directContext callee.lowered.function P
                members.table members.signature shapes members.memberClaims declaration)
    (refined :
      CallsRefineAt ScalarHeapReady program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection P functions
        (primitives.closeCalls P).call)
    (checked :
      JoinBodyReady.checkWith
          (fun declaration => declaration.params.toList.all fun parameter =>
            (shapes parameter.fvarId).isNone)
          (fun declaration =>
            letShapedWith P members.signature shapes true declaration.fvarId declaration.value)
          (constructorShaped shapes) callee.directContext callee.declaration.type
          (fun _ => false) letCheck [] callee.code =
        true)
    (claims : ClaimContext) :
    ScalarShapedCallRefines program runtime
      Program.GeneratedMainInlineHeader.identifiers.projection primitives shapes claims P
      callee.lowered.function callee.declaration callee.code :=
  fun arguments state entryState bodyState result typed shaped claimed bound execution =>
    ReadyCallRun.of_heapBelowNext fun below => ClightCallRunBetween.readyCallRun
      (callee.memberRefinesAt argumentsEnvironment header literalHeader structural compatibility
        literalEnvironment literalRefinement boxing layer certificate composites_eq getters
        functionNames littleEndian (good := ScalarHeapReady) ScalarHeapReady.joinLaws
        members.primitives_eq members.callsShaped members.notPrimitive members.refines
        (fun declaration checked => (letSound declaration checked).imp_right
          (Or.imp_right (Or.imp_left fun read => ⟨read, fun _ _ _ held => held⟩)))
        refined checked claims (step := fun _ => False) (extra := [])
        (fun impossible => False.elim impossible) .done (fun _ _ _ held => held)
        (fun _ member => absurd member List.not_mem_nil) arguments state entryState bodyState
        result typed shaped claimed below bound execution)

end CertiLean.CompCert.V318.Concrete.Runtime

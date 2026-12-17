/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.ClosureContractLet
import CertiLean.Tactic.Header.NatArithClosure

/-!
# Checked `Nat.sub` lets in front of a closure application

`ClosureOwnedBodyReady.natArithApply` certifies `let n := f ys; let z := g xs; next`, a Nat
arithmetic call whose result the closure application consumes among its arguments, in any order
of them, from the `CallLetTarget` of the call, its lowering, its call runs and its growth. This
module gives those premises for `Nat.sub` from Boolean checks that the kernel evaluates:

* `ClosureOwnedBodyReady.natArithApply_ofCallLet`: `natArithApply` at an ordinary call
  (`CallLet`), whose lowering is `CallLet.lowering_setup`, with the result consumed last;
* `ClosureOwnedBodyReady.natSubApply_of_check`: a `let` of `Nat.sub` that passes
  `BodyModule.checkCall` at a call table over the Nat call map `nats` and `ClosureContractLetFresh`
  (no declaration of the module is named `Nat.sub`, and the local is neither owned nor borrowed),
  with an object-emitted type, in front of a closure application with the premises of
  `natArithApply`, is certified at `nats`, at every primitives whose calls are the source model's.
  The call is an ordinary or a standard extern call (`BodyModule.checkCall_elim`, the first
  lowered by `CallLet.lowering_setup`); its runs are `CallLetTarget.countedRunAbove` and its growth
  is `Prim.natSub_object`.

The statement holds for every program, every call table over `nats` and every closure application
with the premises of `natArithApply`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}

/-- `ClosureOwnedBodyReady.natArithApply` at an ordinary call (`CallLet`), whose emission lowers to
the call of its function (`CallLet.lowering_setup`). -/
theorem ClosureOwnedBodyReady.natArithApply_ofCallLet
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime} {paps : List Name}
    {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
    {nats : Name → Option Clight.Function}
    {owned borrowed : List FVarId} {room : Nat}
    {declaration application : LetDecl .impure}
    {next : Code .impure}
    {targets : Name → Option Clight.Function}
    {closure : FVarId}
    {arguments : Array (Arg .impure)}
    {arity : ClosureApplicationHeaderClight.FixedArity}
    {consumed rest : List FVarId}
    (call : CallLet program callee.directContext callee.lowered.function targets declaration)
    (notTail :
      Direct.isTailCall callee.directContext (.let declaration (.let application next)) = false)
    (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
    (grows :
      ∀ {values : List Runtime.Value} {sourceState evaluatedState : Runtime.State}
        {result : Runtime.Value},
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
            Source.Model.leave call.name values sourceState evaluatedState result →
          (evaluatedState = sourceState ∧ ∀ address, result ≠ .heap address) ∨
            ∃ n, (evaluatedState, result) =
              sourceState.allocate (CertiLean.Runtime.HeapObject.initialMPZ n))
    (runs :
      ∀ {code : Name → Value}
        {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)},
        CallsRefineAt (WithCounts 0 (ClosureHeapAnd code extra)) program runtime projectionIds
          P nats primitives.call →
        ∀ {sourceState evaluatedState : Runtime.State} {values : List Runtime.Value}
          {result : Runtime.Value},
          CertiLean.Runtime.OwnedLocalsReady owned borrowed sourceState true →
          CountsFit room sourceState →
          SourceStateTyped callee.directContext sourceState →
          EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave call.name values sourceState evaluatedState
            result →
          (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
            CountedClightCallRunAboveTo (fun _ _ _ => True) (ClosureHeapAnd code extra)
              (ClosureHeapAnd code extra) program runtime projectionIds call.function
              (fun value => GeneratedValueType value declaration.type) 0 0 values sourceState
              evaluatedState result)
    (freshOwned : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
    (freshBorrowed : ∀ other ∈ borrowed, other.name ≠ declaration.fvarId.name)
    (roomFits : 1 + room < 2 ^ 31)
    (header :
      ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader arity)
    (value_eq : application.value = .fvar closure arguments)
    (size_eq : arguments.size = arity.value)
    (objectType : Direct.ofImpureType application.type = .ok Surface.CType.leanObjectPointer)
    (bounded : arguments.size ≤ callee.directContext.closureMaxArgs)
    (argumentTypes :
      CallArgumentTypes callee.directContext (.fvar closure :: arguments.toList)
        (List.replicate (arity.value + 1)
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
    (erasedBox :
      Arg.erased ∈ arguments.toList →
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (arguments_eq :
      arguments.toList.filter (· != .erased) = (consumed ++ [declaration.fvarId]).map .fvar)
    (perm : owned.Perm (closure :: consumed ++ rest))
    (fresh : ∀ other ∈ rest, other.name ≠ application.fvarId.name)
    (keeps : CertiLean.Runtime.ApplicationsKeepReadyBig primitives.applyClosure)
    (rooms : ApplicationsKeepRoom room primitives.applyClosure)
    (nextReady :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
        callee paps (application.fvarId :: rest) [] room next after nats) :
    ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
      paps owned borrowed room (.let declaration (.let application next)) after nats :=
  .natArithApply call.toCallLetTarget
    (by
      intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
      exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
        argumentsLowering fresh⟩)
    notTail variables grows runs freshOwned freshBorrowed roomFits header value_eq size_eq
    objectType bounded argumentTypes erasedBox (.refl _) arguments_eq perm fresh keeps rooms
    nextReady

/-- **A checked `Nat.sub` let in front of a closure application is certified.** A
`let n := Nat.sub ys` (`sub_eq`) with an object-emitted type (`letType`) that passes
`BodyModule.checkCall` (`checked`) at a profile and a call table `module` over the Nat call map
`nats`, and `ClosureContractLetFresh` at the owned and borrowed locals (`checkedFresh`), in front of
a closure application `let z := g xs` with the premises of `ClosureOwnedBodyReady.natArithApply`
(the result among its consumed arguments in any order, `order_perm`), is certified by
`natArithApply` at `nats`, at every primitives whose calls are the source model's (`calls`): the
call target and its lowering are those of the ordinary or standard extern call that
`BodyModule.checkCall_elim` gives, its runs are `CallLetTarget.countedRunAbove` (the call table
maps `Nat.sub` to the call's C function), and every source step of `Nat.sub` keeps the state or
allocates one big number (`Prim.natSub_object`). -/
theorem ClosureOwnedBodyReady.natSubApply_of_check
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime} {paps : List Name}
    {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
    {nats : Name → Option Clight.Function} {owned borrowed : List FVarId} {room : Nat}
    {declaration application : LetDecl .impure} {next : Code .impure} {closure : FVarId}
    {values arguments : Array (Arg .impure)} {arity : ClosureApplicationHeaderClight.FixedArity}
    {consumed rest order : List FVarId} {profileHeader : Program.HeaderBoundary}
    {base : Runtime.Primitives}
    {profile : BodyProfile program runtime projectionIds profileHeader base}
    {module : BodyModule program nats} {index : Nat}
    (calls : primitives.call = Source.Model.prims.call)
    (sub_eq : declaration.value = .fap ``Nat.sub values)
    (letType : Direct.ofImpureType declaration.type = .ok Surface.CType.leanObjectPointer)
    (checked : module.checkCall profile P callee index declaration (.let application next) = true)
    (checkedFresh : ClosureContractLetFresh P owned borrowed [] [] [] declaration = true)
    (roomFits : 1 + room < 2 ^ 31)
    (header :
      ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader arity)
    (value_eq : application.value = .fvar closure arguments)
    (size_eq : arguments.size = arity.value)
    (objectType : Direct.ofImpureType application.type = .ok Surface.CType.leanObjectPointer)
    (bounded : arguments.size ≤ callee.directContext.closureMaxArgs)
    (argumentTypes :
      CallArgumentTypes callee.directContext (.fvar closure :: arguments.toList)
        (List.replicate (arity.value + 1)
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
    (erasedBox :
      Arg.erased ∈ arguments.toList →
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (order_perm : order.Perm (consumed ++ [declaration.fvarId]))
    (arguments_eq : arguments.toList.filter (· != .erased) = order.map .fvar)
    (perm : owned.Perm (closure :: consumed ++ rest))
    (fresh : ∀ other ∈ rest, other.name ≠ application.fvarId.name)
    (keeps : CertiLean.Runtime.ApplicationsKeepReadyBig primitives.applyClosure)
    (rooms : ApplicationsKeepRoom room primitives.applyClosure)
    (nextReady :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
        callee paps (application.fvarId :: rest) [] room next after nats) :
    ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
      paps owned borrowed room (.let declaration (.let application next)) after nats := by
  obtain ⟨moduleFree, locals⟩ := ClosureContractLetFresh.sound checkedFresh
  have undeclared : ∀ d ∈ P, d.name ≠ ``Nat.sub := moduleFree _ _ sub_eq
  have notTail := BodyModule.checkCall_isTailCall_eq_false checked
  have freshOwned : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name :=
    fun other member => locals other (by simp [member])
  have freshBorrowed : ∀ other ∈ borrowed, other.name ≠ declaration.fvarId.name :=
    fun other member => locals other (by simp [member])
  refine BodyModule.checkCall_elim checked (fun call _ variables _ => ?_)
    (fun call _ variables _ _ => ?_)
  · refine .natArithApply call.toCallLetTarget ?loweringO notTail variables ?growsO ?runsO
      freshOwned freshBorrowed roomFits header value_eq size_eq objectType bounded argumentTypes
      erasedBox order_perm arguments_eq perm fresh keeps rooms nextReady
    case loweringO =>
      intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
      exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
        argumentsLowering fresh⟩
    all_goals
      have named : call.name = ``Nat.sub := by
        have same := call.value_eq.symm.trans sub_eq
        injection same
    case growsO =>
      intro _ _ _ _ called
      rw [named] at called
      have step := Source.closedCall_prim_of_undeclared called undeclared
      rw [calls] at step
      exact (CertiLean.Runtime.Prim.natSub_object step).2
    case runsO =>
      intro _ _ refines _ _ _ _ _ _ _ _ called
      exact call.toCallLetTarget.countedRunAbove (by rw [named]; exact undeclared)
        call.functionLookup
        (fun step => by
          rw [calls, named] at step
          exact Prim.natSub_generatedValueType letType step)
        refines called
  · refine .natArithApply call.toCallLetTarget ?loweringE notTail variables ?growsE ?runsE
      freshOwned freshBorrowed roomFits header value_eq size_eq objectType bounded argumentTypes
      erasedBox order_perm arguments_eq perm fresh keeps rooms nextReady
    case loweringE =>
      intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
      obtain rfl : _ = call.surfaceArguments :=
        Except.ok.inj (argumentsEmission.symm.trans call.argumentsEmission)
      exact ⟨_, _, call.lowering_setup destination argumentsLength argumentsLowering fresh⟩
    all_goals
      have named : call.name = ``Nat.sub := by
        have same := call.value_eq.symm.trans sub_eq
        injection same
    case growsE =>
      intro _ _ _ _ called
      rw [named] at called
      have step := Source.closedCall_prim_of_undeclared called undeclared
      rw [calls] at step
      exact (CertiLean.Runtime.Prim.natSub_object step).2
    case runsE =>
      intro _ _ refines _ _ _ _ _ _ _ _ called
      exact call.toCallLetTarget.countedRunAbove (by rw [named]; exact undeclared)
        call.functionLookup
        (fun step => by
          rw [calls, named] at step
          exact Prim.natSub_generatedValueType letType step)
        refines called

end CertiLean.CompCert.V318.Concrete.Runtime

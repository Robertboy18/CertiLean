/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.OwnedCalls
import CertiLean.Simulation.Concrete.Closure.CallStep

/-!
# Checked owned calls of callees that apply closures

The owned call node `ClosureOwnedBodyReady.ownedCall` certifies a `let y := g ys` whose callee `g`
applies closures and receives owned locals of the caller. This module derives that node from the
decidable call check of the body validator (`BodyModule.checkCall`, `Body/Validate.lean`) and the
run of such a call (`ClosureOwnedCallsRefine.ownedCallRun`):

* `ClosureOwnedBodyReady.ofCheckCall`: a `let` whose value is an ordinary call of a generated
  callee `target` certified by `ClosureCasesReady … target []`, that passes `BodyModule.checkCall`,
  whose arguments at the parameters that `target` owns are distinct owned locals of the caller,
  and that is followed by a body certified by `CalleeBodyReadyAt … counted []`, is certified by
  `ClosureOwnedBodyReady`, at every call relation that is `ClosureOwnedCallsRefine` at every code
  map whose closure applications refine.
* `ClosureOwnedBodyReady.ofCheckCallWith`: the part of it that does not depend on the call node,
  from which `ofCheckCall` and the owned call node with pointers (`papCallNode`) are derived.

All results hold for every program, runtime, module, callee and body.
Claim level (1).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace ClosureOwnedBodyReady

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : GeneratedCallee program runtime} {paps : List Name}

/--
**The call node of a checked ordinary call (claim level 1).**
Let `module` be a body module of call targets `targets`, and `declaration` a `let` whose value is
the full application of the generated callee `target` of a declaration of `P` (`value`, `member`)
to `arguments`, which `targets` maps to the lowered function of `target` (`lookup`), which the
emitter of `callee` calls as an ordinary C function (`ordinary`) and which passes the call check
of `module` before `next` (`checked`), and let the arguments at the parameters that `keep`
selects be owned locals `passed` of the caller of distinct names (`kept`, `sub`, `nodup`). Then
`.let declaration next` is certified by `ClosureOwnedBodyReady … paps owned borrowed room` once a
call node `node` certifies it from the call `call` of the check, not a tail call, of erased-free
arguments, of the name and lowered function of `target`, with the types of the parameters of
`target`, the counts of the kept arguments bounded by those of the owned locals, and the type of
the result of `target`, at every last index `after` of the node. `ofCheckCall`
(`ClosureOwnedBodyReady.ownedCall`) and `papCallNode` (`ClosureOwnedBodyReady.ownedPapCall`) are
its two nodes at the default last index.
For every program, runtime, module, callee and body.
-/
theorem ofCheckCallWith {header : Program.HeaderBoundary}
    {profile : BodyProfile program runtime projectionIds header primitives}
    {targets : Name → Option Clight.Function} {module : BodyModule program targets}
    {index : Nat} {declaration : LetDecl .impure} {next : Code .impure}
    {owned borrowed : List FVarId} {room : Nat}
    (checked : module.checkCall profile P callee index declaration next = true)
    (ordinary : ordinaryCall callee.directContext declaration.value = true)
    (target : GeneratedCallee program runtime) (keep : Param .impure → Bool)
    (member : target.declaration ∈ P)
    {arguments : Array (Arg .impure)} {passed : List FVarId}
    (value : declaration.value = .fap target.declaration.name arguments)
    (lookup : targets target.declaration.name = some target.lowered.function)
    (kept :
      keptArguments keep target.declaration.params.toList arguments.toList =
        passed.map Arg.fvar)
    (nodup : (passed.map FVarId.name).Nodup) (sub : ∀ fvarId ∈ passed, fvarId ∈ owned)
    {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
    (node :
      ∀ call : CallLet program callee.directContext callee.lowered.function targets declaration,
        Direct.isTailCall callee.directContext (.let declaration next) = false →
        (∀ argument ∈ call.arguments.toList, argument ≠ .erased) →
        target.declaration.name = call.name →
        target.lowered.function = call.function →
        CallParameterTypes callee.directContext call.arguments.toList
          target.declaration.params.toList →
        (∀ {sourceState : Runtime.State} {values : List Runtime.Value},
          EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
          ParametersTyped target.declaration.params.toList values →
          ∀ value, (keptArguments keep target.declaration.params.toList values).count value ≤
            (owned.filterMap sourceState.read).count value) →
        (∀ value, GeneratedValueType value target.declaration.type →
          GeneratedValueType value declaration.type) →
        ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
          callee paps owned borrowed room (.let declaration next) after) :
    ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
      paps owned borrowed room (.let declaration next) after :=
  BodyModule.checkCall_elim checked
    (fun call parameterTypes variables resultType => by
      have values := call.value_eq.symm.trans value
      injection values with name_eq arguments_eq
      have function_eq : target.lowered.function = call.function := by
        have found := call.functionLookup
        rw [name_eq, lookup] at found
        exact Option.some.inj found
      subst arguments_eq
      exact node call (BodyModule.checkCall_isTailCall_eq_false checked) variables name_eq.symm
        function_eq (CallParameterTypes.of_checkModule parameterTypes _ member name_eq.symm)
        (fun evaluation _ value =>
          keptArguments_count_le kept
            (List.Pairwise.of_map FVarId.name
              (fun _ _ distinct same => distinct (congrArg FVarId.name same)) nodup)
            sub evaluation value)
        (fun value typed =>
          CallResultType.of_checkModule resultType value fun _ =>
            ⟨_, member, name_eq.symm, typed⟩))
    (fun call _ _ _ _ => by
      rw [call.value_eq] at ordinary
      simp [ordinaryCall, call.infoRequired, call.callMode] at ordinary)

/--
**A checked ordinary call that passes owned locals (claim level 1).**
Let `module` be a body module of call targets `targets`, and `declaration` a `let` whose value is
the full application of the generated callee `target` of a declaration of `P` (`value`, `member`)
to `arguments`, which `targets` maps to the lowered function of `target` (`lookup`), which the
emitter of `callee` calls as an ordinary C function (`ordinary`) and which passes the call check
of `module` before `next` (`checked`). Let the body of `target` be certified by
`ClosureCasesReady … target []` on the parameters that `keep` selects as owned locals, no borrowed
local, the room `targetRoom ≤ room` and no tagged and no shared parameter (`ready`), and let the
arguments at these parameters be owned locals `passed` of the caller of distinct names (`kept`,
`sub`, `nodup`). Then, when the closed calls of `P` are `ClosureOwnedCallsRefine` at every code
map whose closure applications refine (`refines`; `ClosureOwnedCallsRefine.of_closedCall` gives it
for a module) and `next` is certified by `CalleeBodyReadyAt … counted []` (`nextReady`) and
passes the setter check of closure bodies (`ClosureLeafReady`, `leaf`),
`.let declaration next` is certified by `ClosureOwnedBodyReady … paps owned borrowed room`, by its
owned call node (`ClosureOwnedBodyReady.ownedCall`) with the runs of
`ClosureOwnedCallsRefine.ownedCallRun`.
For every program, runtime, module, callee and body.
-/
theorem ofCheckCall {header : Program.HeaderBoundary}
    {profile : BodyProfile program runtime projectionIds header primitives}
    {targets : Name → Option Clight.Function} {module : BodyModule program targets}
    {index : Nat} {declaration : LetDecl .impure} {next : Code .impure} {counted : Bool}
    {owned borrowed : List FVarId} {room : Nat}
    (checked : module.checkCall profile P callee index declaration next = true)
    (ordinary : ordinaryCall callee.directContext declaration.value = true)
    (refines :
      ∀ {code : Name → Value},
        CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0 →
        (∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
          {state finalState : Runtime.State} {result : Runtime.Value},
          primitives.applyClosure closureValue values state finalState result →
            result.IsObject) →
        ClosureOwnedCallsRefine certified program runtime projectionIds P primitives functions
          code []
          (Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave))
    (target : GeneratedCallee program runtime) (keep : Param .impure → Bool) {targetRoom : Nat}
    (member : target.declaration ∈ P)
    (paramsNodup : (target.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (baseContext_eq : target.baseContext = resolved.context runtimeBoundary)
    (ready :
      ClosureCasesReady certified program runtime projectionIds P primitives functions target []
        ((target.declaration.params.toList.filter keep).map Param.fvarId) [] targetRoom [] []
        target.code)
    {arguments : Array (Arg .impure)} {passed : List FVarId}
    (value : declaration.value = .fap target.declaration.name arguments)
    (lookup : targets target.declaration.name = some target.lowered.function)
    (kept :
      keptArguments keep target.declaration.params.toList arguments.toList =
        passed.map Arg.fvar)
    (nodup : (passed.map FVarId.name).Nodup) (sub : ∀ fvarId ∈ passed, fvarId ∈ owned)
    (roomFit : targetRoom ≤ room)
    (nextReady :
      CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
        counted [] next)
    (leaf : ClosureLeafReady primitives next) :
    ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
      paps owned borrowed room (.let declaration next) :=
  ofCheckCallWith checked ordinary target keep member value lookup kept nodup sub
    fun call notTail variables name_eq function_eq parameterTypes fewer resultType =>
      .ownedCall call notTail variables
        (ClosureOwnedCallsRefine.ownedCallRun refines target keep member paramsNodup
          baseContext_eq ready name_eq function_eq parameterTypes fewer roomFit resultType)
        nextReady leaf

end ClosureOwnedBodyReady

end CertiLean.CompCert.V318.Concrete.Runtime

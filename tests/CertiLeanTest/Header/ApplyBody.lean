/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureModule
import CertiLean.EndToEnd.Closing.ClosureOwnedCalls
import CertiLean.Simulation.Concrete.Closure.OwnedCalls
import CertiLean.Simulation.Concrete.Closure.Signatures
import CertiLeanTest.Header.ApplyLet

/-!
# The premises of a certified body that applies closures

The premises of `ClosureBodyReadyOn.apply`, of `ClosureBodyReady.closureCountedCallRunTo`, of
`Closing.moduleEntryClosureCountedRefinesWith_linked` and of `Closing.entryClosureCountedRefines`
have instances:

* `applyTo_applyPremises`: the premises of `apply` at the closure application
  `let _x.6 := _uniq.4 _uniq.5` of `applyTo` in the `pairWith` program, at the arity `1` and the
  emission context of its function section: the header declares `lean_apply_1`, the value, size
  and type equations hold, the argument is within the arity bound, the closure and the argument
  have object-pointer types, and no argument is erased;
* the call run at the matched saturating applications of `natAddCall` (`natAddPrimitives`) in
  `ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime`, where the premises
  `applications` and `resultsObjects` are `natAdd_applications` and `natAdd_resultsObjects`
  at headroom 0, for every certified body over these primitives;
* the claim of one body at the same applications (`Closing.entryClosureCountedRefines`, the
  module claim for the empty module), where the callee premise is `natAdd_calleesRun`, the calls
  of `natAddCall` keep the locals and return objects: every body certified by `ClosureBodyReady`
  over these primitives has `ModuleEntryClosureCountedRefinesWith` at headroom 0;
* every body certified by `CalleeBodyReadyAt` is certified by `ClosureBodyReady`
  (`ClosureBodyReadyOn.counted`);
* the premises of `ClosureSignaturesAt.callsRefine` at the module of one declaration whose
  callee's body is certified by `ClosureBodyReady` over a closure map that sends the
  declaration's name to the callee's lowered function, so the body may call itself: no counted
  signatures, the matched saturating applications of `natAddCall` and a declaration name that is
  no modeled extern give `ClosureCallsRefine` for the closed calls of that module;
* the premises of `ClosureOwnedCallsRefine.of_closedCall` at the module of one declaration named
  by no modeled extern: no counted functions, the matched saturating applications of `natAddCall`
  and that name give `ClosureOwnedCallsRefine` for the closed calls of that module;
* the premises of `ClosureOwnedCallsRefine.ownedCallRun` at the same module, at the callee that
  keeps no parameter: `of_closedCall` at every code map gives `refines`, and the run is the `runs`
  premise of `ClosureOwnedBodyReady.ownedCall`, so every ordinary call of that callee in front of
  a body certified by `CalleeBodyReadyAt` is certified by `ClosureOwnedBodyReady`;
* the premises of `keptArguments_count_le` at one owned local passed as the kept argument;
* the premises of `Closing.Input.CalleeEntryReady.headerEntryClosureOwnedCallsRefines` that
  `headerEntryClosureOwnedPapRefines` does not have, from the premises of that claim: no other
  declaration, and a body certified whatever the closed calls are.

One program and one closure application for the first; the others hold for every input, callee,
module, call relation and code map of that program and runtime.
-/

namespace CertiLeanTest.Header.ApplyBody

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLeanTest.Header.NatAddSmall
open CertiLeanTest.Header.ApplyCallees
open CertiLeanTest.Header.ApplyLet

section PairWith

open CertiLean.EndToEnd.PairWith
open CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer (applyOneArity)

/-- **The premises of `apply` have instances.** At the closure application of `applyTo`, at the
arity `applyOneArity` (one) and the emission context `resolved.context runtime`: the header
declares `lean_apply_1`, `value_eq`, `size_eq` and `objectType` hold by `rfl`, `bounded` and
`argumentTypes` are `applyTo_bounded` and `applyTo_argumentTypes`, and no argument is erased, so
`erasedBox` holds. -/
theorem applyTo_applyPremises :
    Nonempty
        (ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
          CertiLean.EndToEnd.Config.lp64Facts.header applyOneArity) ∧
      (applyLet 4 (.num `_x 6)).value =
        .fvar (CertiLean.uniqFVarId 4) #[.fvar (CertiLean.uniqFVarId 5)] ∧
      (#[.fvar (CertiLean.uniqFVarId 5)] : Array (Arg .impure)).size = applyOneArity.value ∧
      Direct.ofImpureType (applyLet 4 (.num `_x 6)).type = .ok Surface.CType.leanObjectPointer ∧
      (#[.fvar (CertiLean.uniqFVarId 5)] : Array (Arg .impure)).size ≤
        (resolved.context runtime).closureMaxArgs ∧
      CallArgumentTypes (resolved.context runtime)
        [.fvar (CertiLean.uniqFVarId 4), .fvar (CertiLean.uniqFVarId 5)]
        (List.replicate (applyOneArity.value + 1)
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) ∧
      Arg.erased ∉ (#[.fvar (CertiLean.uniqFVarId 5)] : Array (Arg .impure)).toList :=
  ⟨applicationHeader, rfl, rfl, rfl, applyTo_bounded, applyTo_argumentTypes, by simp⟩

end PairWith

/-- **The premises of the call run have instances.** At `natAddPrimitives` in
`ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime`, at every code map that sends
`Nat.add` to the pointer to `lean_nat_add`, the premises `applications` and `resultsObjects` of
`ClosureBodyReady.closureCountedCallRunTo` are `natAdd_applications` and `natAdd_resultsObjects`,
so every body certified by `ClosureBodyReady` over these primitives is a `ClosureCountedCallRun` at
headroom 0 (`ClosureCountedCallRun.of_aboveTo`). -/
example {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    (checkedProgramInput : testProgram.input = certified.program)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {R : CertiLean.Source.CallRel (CertiLean.Runtime.model natAddPrimitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        CertiLean.Source.closedCall (rt := CertiLean.Runtime.model natAddPrimitives) P
          natAddPrimitives.call CertiLean.Source.Model.enter CertiLean.Source.Model.leave name
          arguments state finalState result)
    (refined :
      CountedCallsRefine testProgram
        (ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime) projectionIds P
        functions 0 R)
    (entries :
      CountedCallsRefineEntries testProgram
        (ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime) projectionIds P
        functions 0 R)
    {code : Name → Value} {functionBlock : Block}
    (symbol : (clightModel testProgram natAddRuntime).findSymbol natAddId = some functionBlock)
    (codePointer : code ``Nat.add = .pointer functionBlock Offset.zero)
    (callee :
      GeneratedCallee testProgram (ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime))
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (ready :
      ClosureBodyReady certified testProgram
        (ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime) projectionIds P
        natAddPrimitives functions callee [] (fun _ => none) callee.code)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      CertiLean.bindParams (CertiLean.Runtime.model { natAddPrimitives with call := R })
        callee.declaration.params.toList arguments (CertiLean.Source.Model.enter state) =
        some entryState)
    (execution :
      CertiLean.Exec (CertiLean.Runtime.model { natAddPrimitives with call := R }) .empty
        entryState callee.code (.returned result bodyState)) :
    ClosureCountedCallRun testProgram
      (ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime) projectionIds
      callee.lowered.function (GeneratedValueType · callee.declaration.type) code 0
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (CertiLean.Source.Model.leave state bodyState) result :=
  .of_aboveTo (ClosureBodyReady.closureCountedCallRunTo (fun _ _ _ => True) checkedProgramInput
    closed refined entries ClosureCallsRefine.of_none
    (natAdd_applications projectionIds symbol codePointer) natAdd_resultsObjects callee
    baseContext_eq (fun member => by cases member) ready typed bound execution)

/-- **The premises of the claim of one body have instances.** At the matched saturating
applications of `natAddCall` in `ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime`,
for no links, `callees` is `natAdd_calleesRun`, the calls of `natAddCall` keep the locals of the
caller (they end in the state they start from) and return objects (`natAddCall_isObject`), so every
body certified by `ClosureBodyReady` over these applications refines from callers with the counts
(`Closing.entryClosureCountedRefines`, which is `moduleEntryClosureCountedRefinesWith_linked`, at
the empty module, whose member premises hold by `simp`). -/
example {input : CertiLean.EndToEnd.Closing.Input}
    {projectionIds : ProjectionHeaderClight.Identifiers} {globals : CertiLean.GlobalInfo}
    (checkedProgramInput : testProgram.input = input.programCertificate.program)
    {code : Name → Value} {functionBlock : Block}
    (symbol : (clightModel testProgram natAddRuntime).findSymbol natAddId = some functionBlock)
    (codePointer : code ``Nat.add = .pointer functionBlock Offset.zero)
    {function : Clight.Function} {declaration : Decl .impure} {body : Code .impure}
    (entry :
      ∃ callee :
          GeneratedCallee testProgram
            (ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime),
        callee.declaration = declaration ∧
          callee.baseContext = input.resolved.context input.runtime ∧
          callee.lowered.function = function ∧
          ClosureBodyReady input.programCertificate testProgram
            (ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime) projectionIds []
            ((CertiLean.Source.Model.prims.withApplyClosure
              (MatchedApplyClosure natAddCall)).withPartialApply globals)
            (CertiLean.EndToEnd.Closing.moduleLinkedFunctions [] []) callee []
            (fun _ => none) callee.code)
    (value : declaration.value = .code body) :
    CertiLean.EndToEnd.ModuleEntryClosureCountedRefinesWith testProgram
      (ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime) projectionIds globals []
      function declaration body code 0 (MatchedApplyClosure natAddCall) :=
  CertiLean.EndToEnd.Closing.entryClosureCountedRefines (members := []) checkedProgramInput []
    (by simp) (natAdd_calleesRun projectionIds symbol codePointer)
    (by rintro _ _ _ _ _ ⟨-, rfl, -⟩ _; rfl) natAddCall_isObject (by simp) (by simp) (by simp)
    (by
      obtain ⟨callee, declaration_eq, baseContext_eq, function_eq, ready⟩ := entry
      exact ⟨callee, declaration_eq, baseContext_eq, function_eq, ready, fun member => by
        cases member⟩)
    value rfl

/-- **The premises of the closed calls of a module whose callee applies closures have
instances.** At `natAddPrimitives` in `ClosureApplicationRuntimeLayer.extend testProgram
natAddRuntime`, the module `[callee.declaration]` of one callee, named by no modeled extern, whose
body is certified by `ClosureBodyReady` over the closure map that sends the callee's name to its
lowered function (the body may call itself) and at the code map that sends `Nat.add` to the
pointer to `lean_nat_add`: the signatures that map no name are ready (every field holds since
no name has a signature and no function is mapped), the callee map that sends the callee's name to
`callee` satisfies the other fields, no primitive call answers the callee's name (so the primitive
calls are `DeclaredNonvoid`, by `DeclaredNonvoid.of_outside`), and the closed calls of the module
are `ClosureCallsRefine` (`ClosureSignaturesAt.callsRefine`). -/
example {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    (checkedProgramInput : testProgram.input = certified.program)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {code : Name → Value} {functionBlock : Block}
    (symbol : (clightModel testProgram natAddRuntime).findSymbol natAddId = some functionBlock)
    (codePointer : code ``Nat.add = .pointer functionBlock Offset.zero)
    (callee :
      GeneratedCallee testProgram (ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime))
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (notExtern : callee.declaration.name ∉ CertiLean.Source.primNames)
    (ready :
      ClosureBodyReady certified testProgram
        (ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime) projectionIds
        [callee.declaration] natAddPrimitives (fun _ => none) callee []
        (fun name => if name = callee.declaration.name then some callee.lowered.function else none)
        callee.code) :
    ClosureCallsRefine testProgram
      (ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime) projectionIds
      [callee.declaration]
      (fun name => if name = callee.declaration.name then some callee.lowered.function else none)
      code
      (CertiLean.Source.closedCall (rt := CertiLean.Runtime.model natAddPrimitives)
        [callee.declaration] natAddPrimitives.call CertiLean.Source.Model.enter
        CertiLean.Source.Model.leave) := by
  have single :
      ∀ {name : Name}
        {other :
          GeneratedCallee testProgram
            (ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime)},
        (if name = callee.declaration.name then some callee else none) = some other →
          other = callee ∧ name = callee.declaration.name := by
    intro name other found
    split at found
    · exact ⟨(Option.some.inj found).symm, ‹_›⟩
    · cases found
  exact
    (ClosureSignaturesAt.callsRefine (counted := false) (functions := fun _ => none) (paps := [])
      (signatures := fun _ => none)
      (callees := fun name => if name = callee.declaration.name then some callee else none)
      { signaturesReady :=
          { checkedProgramInput
            cost_eq := fun found => nomatch found
            member := fun found => nomatch found
            name_eq := fun found => nomatch found
            declaration_eq := fun _ _ found => nomatch found
            functionLookup := fun found => nomatch found
            baseContext_eq := fun found => nomatch found
            ready := fun found => nomatch found
            primitive := fun _ _ _ _ _ _ => rfl
            unmapped := fun _ _ _ _ _ => rfl
            primitiveRuns := fun _ _ => CountedCallsRefine.of_none }
        lookup := fun {name} {function} mapped => by
          by_cases same : name = callee.declaration.name
          · rw [ite_eq_left same] at mapped
            exact ⟨callee, ite_eq_left same, Option.some.inj mapped⟩
          · rw [ite_eq_right same] at mapped
            cases mapped
        member := fun found => by
          obtain ⟨rfl, -⟩ := single found
          exact List.mem_singleton.2 rfl
        name_eq := fun found => by
          obtain ⟨rfl, same⟩ := single found
          exact same.symm
        declaration_eq := fun _ _ found _ member _ => by
          obtain ⟨rfl, -⟩ := single found
          exact List.mem_singleton.1 member
        baseContext_eq := fun found => by
          obtain ⟨rfl, -⟩ := single found
          exact baseContext_eq
        ready := fun found => by
          obtain ⟨rfl, -⟩ := single found
          exact ready
        primitive := fun name _ _ _ _ primitive => by
          show (if name = callee.declaration.name then some callee else none) = none
          rw [ite_eq_right]
          rintro rfl
          exact notExtern (CertiLean.Source.Model.Prim.mem_primNames primitive)
        codePointers := fun _ _ member => nomatch member
        applications := natAdd_applications projectionIds symbol codePointer
        resultsObjects := natAdd_resultsObjects }
      (DeclaredNonvoid.of_outside fun _ _ _ _ _ primitive _ member same => by
        obtain rfl := List.mem_singleton.1 member
        subst same
        exact notExtern (CertiLean.Source.Model.Prim.mem_primNames primitive))).2.2

/-- **The premises of the closed calls of a module whose callees release owned parameters have
instances.** At `natAddPrimitives` in `ClosureApplicationRuntimeLayer.extend testProgram
natAddRuntime`, the module `[declaration]` of one declaration named by no modeled extern and the
code map that sends `Nat.add` to the pointer to `lean_nat_add`: no function is mapped, so the
closed calls are counted runs of the mapped functions (`CountedCallsRefine.of_none`), the
applications and results are `natAdd_applications` and `natAdd_resultsObjects`, the one name is
distinct and no primitive call answers it, so the closed calls of the module are
`ClosureOwnedCallsRefine` (`ClosureOwnedCallsRefine.of_closedCall`). -/
example {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    (checkedProgramInput : testProgram.input = certified.program)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {code : Name → Value} {functionBlock : Block}
    (symbol : (clightModel testProgram natAddRuntime).findSymbol natAddId = some functionBlock)
    (codePointer : code ``Nat.add = .pointer functionBlock Offset.zero)
    {declaration : Decl .impure}
    (notExtern : declaration.name ∉ CertiLean.Source.primNames) :
    ClosureOwnedCallsRefine certified testProgram
      (ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime) projectionIds
      [declaration] natAddPrimitives (fun _ => none) code []
      (CertiLean.Source.closedCall (rt := CertiLean.Runtime.model natAddPrimitives)
        [declaration] natAddPrimitives.call CertiLean.Source.Model.enter
        CertiLean.Source.Model.leave) :=
  ClosureOwnedCallsRefine.of_closedCall checkedProgramInput CountedCallsRefine.of_none
    (fun _ _ _ _ _ _ _ mapped => nomatch mapped)
    (natAdd_applications projectionIds symbol codePointer) natAdd_resultsObjects
    (by simp) (by
      intro name _ _ _ _ primitive d member same
      rw [List.mem_singleton.1 member] at same
      subst same
      exact notExtern (CertiLean.Source.Model.Prim.mem_primNames primitive))

/-- **The premises of an owned call have instances.** In the module and at the primitives of the
example above, at a callee `target` of its declaration whose body is certified by
`ClosureCasesReady` with no owned, tagged or shared parameter (`keep = fun _ => false`) at room 0:
`refines` is `ClosureOwnedCallsRefine.of_closedCall` at every code map, `fewer` holds since the
callee keeps no argument (`keptArguments_false`) and `roomFit` since the room is 0; so the ordinary
call of `target` in front of a body certified by `CalleeBodyReadyAt` and the setter check at
`calls = false` (`ClosureLeafReady`) is certified by `ClosureOwnedBodyReady` (`ownedCall`) from
every owned and borrowed locals and room. -/
example {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    (checkedProgramInput : testProgram.input = certified.program)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {declaration : Decl .impure}
    (notExtern : declaration.name ∉ CertiLean.Source.primNames)
    {callee target :
      GeneratedCallee testProgram (ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime)}
    (member : target.declaration ∈ [declaration])
    (paramsNodup : (target.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (baseContext_eq : target.baseContext = resolved.context runtimeBoundary)
    (ready :
      ClosureCasesReady certified testProgram
        (ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime) projectionIds
        [declaration] natAddPrimitives (fun _ => none) target []
        ((target.declaration.params.toList.filter fun _ => false).map Param.fvarId) [] 0 [] []
        target.code)
    {owned borrowed : List FVarId} {room : Nat}
    {letDeclaration : LetDecl .impure} {next : Code .impure} {counted : Bool}
    {targets : Name → Option Clight.Function}
    (call :
      CallLet testProgram callee.directContext callee.lowered.function targets letDeclaration)
    (notTail : Direct.isTailCall callee.directContext (.let letDeclaration next) = false)
    (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
    (name_eq : target.declaration.name = call.name)
    (function_eq : target.lowered.function = call.function)
    (parameterTypes :
      CallParameterTypes callee.directContext call.arguments.toList
        target.declaration.params.toList)
    (resultType :
      ∀ value, GeneratedValueType value target.declaration.type →
        GeneratedValueType value letDeclaration.type)
    (nextReady :
      CalleeBodyReadyAt certified testProgram
        (ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime) projectionIds
        [declaration] natAddPrimitives (fun _ => none) callee counted [] next)
    (leaf : ClosureLeafReady natAddPrimitives next) :
    ClosureOwnedBodyReady certified testProgram
      (ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime) projectionIds
      [declaration] natAddPrimitives (fun _ => none) callee [] owned borrowed room
      (.let letDeclaration next) :=
  .ownedCall call notTail variables
    (ClosureOwnedCallsRefine.ownedCallRun
      (fun applications resultsObjects =>
        ClosureOwnedCallsRefine.of_closedCall checkedProgramInput CountedCallsRefine.of_none
          (fun _ _ _ _ _ _ _ mapped => nomatch mapped) applications resultsObjects (by simp) (by
            intro name _ _ _ _ primitive d member same
            rw [List.mem_singleton.1 member] at same
            subst same
            exact notExtern (CertiLean.Source.Model.Prim.mem_primNames primitive)))
      target (fun _ => false) member paramsNodup baseContext_eq ready name_eq function_eq
      parameterTypes
      (fun _ typed value => by
        rw [keptArguments_false typed, List.count_nil]
        exact Nat.zero_le _)
      (Nat.zero_le room) resultType)
    nextReady leaf


/-- **The premises of `keptArguments_count_le` have an instance.** The local `x`, owned by the
caller and passed as the one argument beyond the last parameter of an empty parameter list
(`keptArguments` keeps it): distinct and owned, so the kept values occur at most as often among
the reads of the owned locals `[x]`, at every state and every evaluation of the arguments. -/
example (x : FVarId) {primitives : CertiLean.Runtime.Primitives}
    {state : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
    (evaluation :
      CertiLean.EvalArgs (CertiLean.Runtime.model primitives) state [.fvar x] values)
    (value : CertiLean.Runtime.Value) :
    (keptArguments (fun _ => true) [] values).count value ≤
      ([x].filterMap state.read).count value :=
  keptArguments_count_le (passed := [x]) rfl (by simp) (fun _ member => member) evaluation value

/-- Every body certified by `CalleeBodyReadyAt` is certified by `ClosureBodyReadyOn`, the inductive
part of the entry premise `ClosureBodyReady` of the module claim, at every callee whose body the
counted validator certifies. -/
example {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime} {counted : Bool}
    {closures : Name → Option Clight.Function}
    (ready :
      CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
        counted [] callee.code) :
    ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
      [] closures callee.code :=
  .counted ready

section OwnedCalls

open CertiLean.EndToEnd
open CertiLean.EndToEnd.Closing

/-- **The premises of the claim of a body whose calls pass owned locals have instances.** For the
premises of `headerEntryClosureOwnedPapRefines` over the module `members ++ []`, no other
declaration is linked (`unlinked`, vacuous at `others = []`) and a body certified by
`ClosureCasesReady` is certified from any closed calls (`bodyReady` constant), so
`headerEntryClosureOwnedCallsRefines` gives the claim of the body. -/
example {input : Input} (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    (inline : input.inlineClosure = true) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {members : List Input}
    {globals : CertiLean.GlobalInfo} (keep tagged shared : Param .impure → Bool) (room : Nat)
    (closures : Bool) (sharedClosures : closures = true → ∀ param, shared param = false)
    {paps : List Name}
    {call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {code : Name → Value}
    (callees :
      CalleesRun (input.headerProgram inline) (input.headerRuntime inline)
        Program.GeneratedMainInlineHeader.identifiers.projection code call)
    (reads :
      ∀ name arguments state finalState result,
        call name arguments state finalState result →
          ∀ fvarId, finalState.read fvarId = state.read fvarId)
    (results :
      ∀ {name : Name} {arguments : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        call name arguments state finalState result → result.IsObject)
    (memberCallees :
      ∀ member ∈ members,
        ∃ callee :
            GeneratedCallee (input.headerProgram inline)
              (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
                (input.headerRuntime inline)),
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            CalleeBodyReadyAt input.programCertificate (input.headerProgram inline)
              (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
                (input.headerRuntime inline))
              Program.GeneratedMainInlineHeader.identifiers.projection
              ((members ++ []).map Input.declaration)
              ((CertiLean.Source.Model.prims.withApplyClosure
                (MatchedApplyClosure call)).withPartialApply globals)
              (moduleLinkedFunctions members links) callee true [] callee.code)
    (notExtern :
      ∀ member ∈ members ++ [], member.declaration.name ∉ CertiLean.Source.primNames)
    (nodup : ((members ++ []).map fun member : Input => member.declaration.name).Nodup)
    (paramsNodup : (input.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (pointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
            (ready.callee body (input.headerProgram inline)
              (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
                (input.headerRuntime inline))).directContext
            LP64ClightContext.context f info)
        block,
        (clightModel (input.headerProgram inline)
            (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
              (input.headerRuntime inline))).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    (bodyReady :
      ClosureCasesReady input.programCertificate (input.headerProgram inline)
        (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
          (input.headerRuntime inline))
        Program.GeneratedMainInlineHeader.identifiers.projection
        ((members ++ []).map Input.declaration)
        ((CertiLean.Source.Model.prims.withApplyClosure
          (MatchedApplyClosure call)).withPartialApply globals)
        (moduleLinkedFunctions members links)
        (ready.callee body (input.headerProgram inline)
          (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
            (input.headerRuntime inline)))
        paps ((input.declaration.params.toList.filter keep).map Param.fvarId) [] room
        ((input.declaration.params.toList.filter tagged).map Param.fvarId)
        ((input.declaration.params.toList.filter shared).map Param.fvarId) input.code)
    (guarded :
      CertiLean.Runtime.declsGuarded false (members.map Input.declaration) = true) :
    ModuleEntryClosureOwnedRefines (input.headerProgram inline)
      (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
        (input.headerRuntime inline))
      Program.GeneratedMainInlineHeader.identifiers.projection globals
      ((members ++ []).map Input.declaration) input.function input.declaration input.code
      code keep tagged shared room closures (MatchedApplyClosure call) :=
  ready.headerEntryClosureOwnedCallsRefines body inline links linked keep tagged shared room
    closures sharedClosures callees reads results memberCallees
    (fun _ member => nomatch member) notExtern nodup paramsNodup pointers (fun _ => bodyReady)
    guarded

end OwnedCalls

end CertiLeanTest.Header.ApplyBody

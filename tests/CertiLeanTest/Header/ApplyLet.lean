/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureCounted
import CertiLeanTest.Header.ApplyCallees
import CertiLean.EndToEnd.PairWith.Certificate

/-!
# The premises of the counted closure-application `let` at a real callee

The closure premises of `LocatedEntryRelation.countedClosureApplicationLetRecursive` and of
`ClosureCountedCallRun` have instances:

* `natAdd_applications`: the application premise `applications` at the source primitives with the
  matched saturating applications of `natAddCall` (`natAdd_applicationsRefine`), in
  `ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime` at headroom 0;
* `natAdd_resultsObjects`: the result premise `resultsObjects` at the same primitives, as every
  call of `natAddCall` returns a tagged natural (`MatchedApplyClosure.isObject`);
* `closures_empty`: the closure premise of `ClosureCountedCallRun` holds at the empty heap, in
  every memory and at every code map;
* the counted claim `EndToEnd.EntryCountedRefines` and its form `EndToEnd.EntryCountedRefinesWith`
  at the matched applications of `natAddCall` give `EndToEnd.EntryClosureCountedRefines` at every
  code map (`EntryCountedRefinesWith.entryClosureCountedRefines`), so no present claim weakens;
* `applyTo_bounded`, `applyTo_argumentTypes` and `applyTo_argumentsSetup`: the arity, type and
  setup premises at the closure application `let _x.6 := _uniq.4 _uniq.5` of `applyTo` in the
  `pairWith` program, and the lowering `closureApplicationLowering` of that `let` to the call of
  `lean_apply_1`.

One program and one callee for the first two and the last; the other two hold for every program.
-/

namespace CertiLeanTest.Header.ApplyLet

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLeanTest.Header.NatAddSmall
open CertiLeanTest.Header.ApplyCallees

/-- The source primitives with the matched saturating applications of `natAddCall`. -/
abbrev natAddPrimitives : CertiLean.Runtime.Primitives :=
  CertiLean.Source.Model.prims.withApplyClosure (MatchedApplyClosure natAddCall)

/-- Every call of `natAddCall` returns an object, the tagged sum. -/
theorem natAddCall_isObject {name : Name} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call : natAddCall name arguments state finalState result) : result.IsObject := by
  obtain ⟨-, -, _, _, -, -, rfl⟩ := call
  trivial

/-- **The application premise has an instance.** The premise `applications` of
`countedClosureApplicationLetRecursive` at `natAddPrimitives`, for every code map that sends
`Nat.add` to the pointer to `lean_nat_add`. -/
theorem natAdd_applications (projectionIds : ProjectionHeaderClight.Identifiers)
    {code : Name → Value} {functionBlock : Block}
    (symbol : (clightModel testProgram natAddRuntime).findSymbol natAddId = some functionBlock)
    (codePointer : code ``Nat.add = .pointer functionBlock Offset.zero) :
    CountedApplicationsRefine (ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime)
      projectionIds code natAddPrimitives.applyClosure 0 :=
  natAdd_applicationsRefine projectionIds symbol codePointer

/-- **The result premise has an instance.** The premise `resultsObjects` of
`countedClosureApplicationLetRecursive` at `natAddPrimitives`. -/
theorem natAdd_resultsObjects {closure : CertiLean.Runtime.Value}
    {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (applied : natAddPrimitives.applyClosure closure values state finalState result) :
    result.IsObject :=
  MatchedApplyClosure.isObject natAddCall_isObject applied

/-- The matched application of `natAddApplication` is an application of `natAddPrimitives`, so the
two premises above are met by a run. -/
example :
    natAddPrimitives.applyClosure closureAllocation.2 [.tagged 5] closureAllocation.1
      (closureAllocation.1.eraseObject 0) (.tagged 8) :=
  natAddApplication

/-- **The closure premise of the entry has an instance.** The empty heap holds no closure, so its
closure objects are related in every memory, at every embedding and code map. -/
theorem closures_empty {sourceNext : SourceAddress} {targetNext : Block}
    (embedding : BlockEmbedding sourceNext targetNext) (code : Name → Value)
    (memory : Memory.State) :
    EmbeddedClosureHeapRelation embedding code CertiLean.Runtime.State.empty.heap memory := by
  intro address object _ _ _ lookup
  cases lookup

/-- **No present claim weakens.** The counted claim `EntryCountedRefines` of every program,
function, body, headroom and partial applications gives `EntryClosureCountedRefines` at every code
map. -/
example {program : CheckedProgram} {function : Clight.Function} {declaration : Decl .impure}
    {body : Code .impure} {headroom : Nat} {globals : CertiLean.GlobalInfo}
    (claim :
      CertiLean.EndToEnd.EntryCountedRefines program function declaration body headroom globals)
    (code : Name → Value) :
    CertiLean.EndToEnd.EntryClosureCountedRefines program
      (CertiLean.EndToEnd.dispatcher program) CertiLean.EndToEnd.dispatcherIds function
      declaration body code headroom globals CertiLean.Source.Model.prims.applyClosure :=
  CertiLean.EndToEnd.EntryCountedRefinesWith.entryClosureCountedRefines claim code

/-- The claim form at the matched saturating applications of `natAddCall`
(`natAddPrimitives`): the counted claim there gives `EntryClosureCountedRefines` at every code
map. -/
example {program : CheckedProgram} {function : Clight.Function} {declaration : Decl .impure}
    {body : Code .impure} {headroom : Nat} {globals : CertiLean.GlobalInfo}
    (claim :
      CertiLean.EndToEnd.EntryCountedRefinesWith program function declaration body headroom
        globals (MatchedApplyClosure natAddCall))
    (code : Name → Value) :
    CertiLean.EndToEnd.EntryClosureCountedRefines program
      (CertiLean.EndToEnd.dispatcher program) CertiLean.EndToEnd.dispatcherIds function
      declaration body code headroom globals (MatchedApplyClosure natAddCall) :=
  claim.entryClosureCountedRefines code

section PairWith

open CertiLean.EndToEnd.PairWith
open CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer (applyOneArity)

/-- **The arity premise has an instance.** The one argument of the closure application of
`applyTo` is within the closure arity bound of its emission context. -/
theorem applyTo_bounded :
    (#[.fvar (CertiLean.uniqFVarId 5)] : Array (Arg .impure)).size ≤
      (resolved.context runtime).closureMaxArgs := by
  decide +kernel

/-- **The type premise has an instance.** The closure and the argument of the closure application
of `applyTo` have object-pointer Clight types. -/
theorem applyTo_argumentTypes :
    CallArgumentTypes (resolved.context runtime)
      [.fvar (CertiLean.uniqFVarId 4), .fvar (CertiLean.uniqFVarId 5)]
      (List.replicate (applyOneArity.value + 1)
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) :=
  CallArgumentTypes.of_check _ _ (by decide +kernel)

/-- **The setup premise has an instance.** The closure application of `applyTo` has variable
arguments, so it has `CallArgumentsSetups` with the empty setup, at every primitives, program,
runtime and local environment. -/
theorem applyTo_argumentsSetup {primitives : CertiLean.Runtime.Primitives}
    {program : CheckedProgram} {interface : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program interface)} :
    CallArgumentsSetups primitives program interface projectionIds (resolved.context runtime)
      targetLocals
      [.fvar (CertiLean.uniqFVarId 4), .fvar (CertiLean.uniqFVarId 5)]
      (List.replicate (applyOneArity.value + 1)
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) :=
  AllocationRemainingFVarReads.callArgumentsSetups_of_variables applyTo_argumentTypes (by simp)

/-- The closure application of `applyTo` lowers to the setup, the call of `lean_apply_1` into a
fresh temporary and the store into the destination local, at every lowering state. -/
example (loweringState argumentState : ToClight.State) :=
  closureApplicationLowering (Classical.choice applicationHeader)
    (loweringState := loweringState) (argumentState := argumentState)
    (declaration := applyLet 4 (.num `_x 6)) (directContext := resolved.context runtime) rfl rfl
    applyTo_bounded rfl applyTo_argumentTypes

end PairWith

end CertiLeanTest.Header.ApplyLet

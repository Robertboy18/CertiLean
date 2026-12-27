/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.Wrapper

/-! # Forwarding wrappers on the line route

These theorems close a wrapper call with the existing body claim
`ModuleEntryClosureSpinesRefinesTo` of the one member it calls, both functions being checked by
`LineCalleeReady`. `ClosureWrapperRefines` and `ScalarWrapperRefines` state the wrapper claim: for
arguments forwarded in call order that satisfy `ClosureEntryPre`, a source run of the wrapper gives
`ClightCallRunAt` with the counts and the closure heap relation. `LineCalleeReady.closureWrapper`
proves the first for a body that binds the call of the member and returns a local;
`LineCalleeReady.wrapperThen` and `LineCalleeReady.scalarWrapper` prove the second for a scalar
prefix, the call and then a suffix with `NoFurtherCalls` or a return. They also need
`CalleeBodyReady` for the wrapper, a common base context, and a code map that sends each partially
applied function of the member to the block of its symbol.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- A wrapper of one closure callee, including a recursive callee. Check ownership
and spine conditions on the arguments forwarded by the wrapper in call order.
The Clight call preserves the counts and the closure heap relation. -/
def ClosureWrapperRefines (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (globals : GlobalInfo)
    (input member : Closing.Input) (args : Array (Arg .impure)) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (spines : List (FVarId × List Nat))
    (room : Nat) (closures : Bool)
    (applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  let prim := (Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals
    [member.declaration]
  ∀ arguments state entryState result bodyState forwarded,
    ParametersTyped input.declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model prim) input.declaration.params.toList arguments
      (Source.Model.enter state) = some entryState →
    forwardedArguments prim input.declaration.params.toList arguments state args.toList =
      some forwarded →
    ClosureEntryPre member.declaration.params.toList keep tagged shared spines room closures
      forwarded state →
    Exec (CertiLean.Runtime.model prim) .empty entryState input.code (.returned result bodyState) →
    ClightCallRunAt (WithCounts 0 fun allocation source memory =>
        EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
      program runtime ids input.function (GeneratedValueType · input.declaration.type)
      (nonvoidEntries input.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/-- A wrapper with tracked paths at its one direct call. -/
def PathWrapper (wide : Bool) (init : ForwardScalars) (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (globals : GlobalInfo)
    (input member : Closing.Input) (args : Array (Arg .impure)) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (spines : List (FVarId × List Nat))
    (room : Nat) (closures : Bool)
    (applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  let prim := (Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals
    [member.declaration]
  ∀ arguments state entryState result bodyState forwarded,
    ParametersTyped input.declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model prim) input.declaration.params.toList arguments
      (Source.Model.enter state) = some entryState →
    Source.Readback.evalArgs? (CertiLean.Runtime.model prim) (init.frame entryState) args.toList =
      some forwarded →
    PathPre wide member.declaration.params.toList keep tagged shared spines room closures
      forwarded state →
    Exec (CertiLean.Runtime.model prim) .empty entryState input.code (.returned result bodyState) →
    ClightCallRunAt (WithCounts 0 fun allocation source memory =>
        EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
      program runtime ids input.function (GeneratedValueType · input.declaration.type)
      (nonvoidEntries input.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/-- A wrapper that initializes scalar arguments before calling a closure loop. Check ownership
and spine conditions on the arguments forwarded by the wrapper in call order.
The Clight call preserves the counts and the closure heap relation. -/
def ScalarWrapperRefines (init : ForwardScalars) (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (globals : GlobalInfo)
    (input member : Closing.Input) (args : Array (Arg .impure)) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (spines : List (FVarId × List Nat))
    (room : Nat) (closures : Bool)
    (applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  let prim := (Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals
    [member.declaration]
  ∀ arguments state entryState result bodyState forwarded,
    ParametersTyped input.declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model prim) input.declaration.params.toList arguments
      (Source.Model.enter state) = some entryState →
    Source.Readback.evalArgs? (CertiLean.Runtime.model prim) (init.frame entryState) args.toList =
      some forwarded →
    ClosureEntryPre member.declaration.params.toList keep tagged shared spines room closures
      forwarded state →
    Exec (CertiLean.Runtime.model prim) .empty entryState input.code (.returned result bodyState) →
    ClightCallRunAt (WithCounts 0 fun allocation source memory =>
        EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
      program runtime ids input.function (GeneratedValueType · input.declaration.type)
      (nonvoidEntries input.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

section

variable {wide : Bool} (init : ForwardScalars) (input member : Closing.Input)
    (ready : input.LineCalleeReady) (memberReady : member.LineCalleeReady)
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo} {code : Name → Value}
    {keep tagged shared : Param .impure → Bool} {spines : List (FVarId × List Nat)} {room : Nat}
    {closures : Bool}
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}

include input member ready memberReady program runtime ids globals code keep tagged shared
    spines room closures applyClosure

/-- Check the initialized wrapper with the same callee certificate as direct forwarding.
The line checks supply the generated wrapper, the callee's code and its C arity.
The shared base context lets both bodies use the same code pointers. -/
theorem Closing.Input.LineCalleeReady.wrapperPaths
    (claim : ModulePathRuns wide program runtime ids globals [member.declaration]
      member.function member.declaration member.code code keep tagged shared spines room closures
      applyClosure)
    (checked : program.input = input.programCertificate.program)
    {functions : Name → Option Clight.Function}
    (lookup : functions member.declaration.name = some member.function)
    (bodyReady : CalleeBodyReady input.programCertificate program runtime ids [member.declaration]
      ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
      functions (ready.callee program runtime) input.code)
    {decl : LetDecl .impure} {args : Array (Arg .impure)} {suffix : Code .impure}
    (free : NoFurtherCalls suffix)
    (shape : input.code = init.wrap (.let decl suffix))
    (target : decl.value = .fap member.declaration.name args)
    (sameBase : (memberReady.callee program runtime).baseContext =
      (ready.callee program runtime).baseContext)
    (pointers : ∀ {f : Name} {info : Direct.FunctionInfo}
      (source : PartialApplicationSourceFunction member.directContext LP64ClightContext.context f info)
      block, (clightModel program runtime).findSymbol source.identifier = some block →
        code f = .pointer block Offset.zero) :
    PathWrapper wide init program runtime ids globals input member args code keep tagged shared
      spines room closures applyClosure := by
  intro arguments state entryState result bodyState forwarded typed bound order pre execution
  exact claim.wrapperPaths init (List.mem_singleton_self _) (by simp)
    memberReady.value memberReady.notExtern lookup memberReady.parameters_length checked
    (ready.callee program runtime) rfl (fun {_ _} source block found =>
      pointers (source.transport (GeneratedCallee.requireFunction_directContext_eq
        (target := memberReady.callee program runtime) (callee := ready.callee program runtime)
        sameBase _)) block found) bodyReady free shape target typed bound order pre execution

variable
    (claim : ModuleEntryClosureSpinesRefinesTo program runtime ids globals [member.declaration]
      member.function member.declaration member.code code keep tagged shared spines room closures
      applyClosure)
    (checked : program.input = input.programCertificate.program) {functions : Name → Option Clight.Function}
    (lookup : functions member.declaration.name = some member.function)
    (bodyReady : CalleeBodyReady input.programCertificate program runtime ids [member.declaration]
      ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
      functions (ready.callee program runtime) input.code) {decl : LetDecl .impure} {args : Array (Arg .impure)}

include claim checked functions lookup bodyReady decl args

/-- Close a forwarding call using the callee's existing body certificate.
The line checks supply the generated wrapper, the callee's code and its C arity.
The shared base context lets both bodies use the same code pointers. -/
theorem Closing.Input.LineCalleeReady.closureWrapper
    {x : FVarId}
    (shape : input.code = .let decl (.return x))
    (target : decl.value = .fap member.declaration.name args)
    (sameBase : (memberReady.callee program runtime).baseContext =
      (ready.callee program runtime).baseContext)
    (pointers : ∀ {f : Name} {info : Direct.FunctionInfo}
      (source : PartialApplicationSourceFunction member.directContext LP64ClightContext.context f info)
      block, (clightModel program runtime).findSymbol source.identifier = some block →
        code f = .pointer block Offset.zero) :
    ClosureWrapperRefines program runtime ids globals input member args code keep tagged shared
      spines room closures applyClosure := by
  intro arguments state entryState result bodyState forwarded typed bound order pre execution
  exact claim.wrapper (List.mem_singleton_self _) (by simp)
    memberReady.value memberReady.notExtern lookup memberReady.parameters_length checked
    (ready.callee program runtime) rfl (fun {_ _} source block found =>
      pointers (source.transport (GeneratedCallee.requireFunction_directContext_eq
        (target := memberReady.callee program runtime) (callee := ready.callee program runtime)
        sameBase _)) block found) bodyReady shape target typed bound order pre execution

/-- Check the initialized wrapper with the same callee certificate as direct forwarding.
The line checks supply the generated wrapper, the callee's code and its C arity.
The shared base context lets both bodies use the same code pointers. -/
theorem Closing.Input.LineCalleeReady.wrapperThen
    {suffix : Code .impure}
    (free : NoFurtherCalls suffix)
    (shape : input.code = init.wrap (.let decl suffix))
    (target : decl.value = .fap member.declaration.name args)
    (sameBase : (memberReady.callee program runtime).baseContext =
      (ready.callee program runtime).baseContext)
    (pointers : ∀ {f : Name} {info : Direct.FunctionInfo}
      (source : PartialApplicationSourceFunction member.directContext LP64ClightContext.context f info)
      block, (clightModel program runtime).findSymbol source.identifier = some block →
        code f = .pointer block Offset.zero) :
    ScalarWrapperRefines init program runtime ids globals input member args code keep tagged shared
      spines room closures applyClosure :=
  wrapperPaths (wide := false) init input member ready memberReady claim checked lookup
    bodyReady free shape target sameBase pointers

/-- Check the initialized wrapper with the same callee certificate as direct forwarding.
The line checks supply the generated wrapper, the callee's code and its C arity.
The shared base context lets both bodies use the same code pointers. -/
theorem Closing.Input.LineCalleeReady.scalarWrapper
    {x : FVarId}
    (shape : input.code = init.wrap (.let decl (.return x)))
    (target : decl.value = .fap member.declaration.name args)
    (sameBase : (memberReady.callee program runtime).baseContext =
      (ready.callee program runtime).baseContext)
    (pointers : ∀ {f : Name} {info : Direct.FunctionInfo}
      (source : PartialApplicationSourceFunction member.directContext LP64ClightContext.context f info)
      block, (clightModel program runtime).findSymbol source.identifier = some block →
        code f = .pointer block Offset.zero) :
    ScalarWrapperRefines init program runtime ids globals input member args code keep tagged shared
      spines room closures applyClosure :=
  wrapperThen init input member ready memberReady claim checked lookup bodyReady (.ret x)
    shape target sameBase pointers

end

end CertiLean.EndToEnd

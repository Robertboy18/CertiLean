/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.ScalarPrefixHeader
import CertiLean.Runtime.Contract.JoinedCall
import CertiLean.Simulation.Concrete.Body.ScalarMember
import CertiLean.Simulation.Concrete.Body.ScalarLetCheck

/-!
# Callees with a prefix of join points and field reads that keep the scalar areas of the heap

A body that `ScalarPrefix.check` accepts with no leaf and `let` steps that are calls
(`JoinCallStep`) and field reads only reads the heap, so its call keeps the relation of the scalar
and `usize` areas of the constructor objects of the source heap (`ScalarHeapReady`) for the caller:

* `Closing.Input.CalleeEntryReady.scalarPrefixCallRunAt`: for an input whose `CalleeEntryReady`
  holds, evaluated with the inline-closure header, whose body has the facts `ScalarPrefixBody` and
  passes `ScalarPrefix.check` with the call `let`s of `extraCheck` alone, the Clight function
  `input.function` has `ClightCallRunAt ScalarHeapReady` for every primitives and call relation
  `R` of closed calls whose typed calls refine under `ScalarHeapReady` (among them the closed calls
  of the module) (`JoinedCallee.scalarHeapCallRunAt_of_steps` at the callee
  `CalleeEntryReady.scalarPrefixCallee`);
* `Closing.Input.CalleeEntryReady.scalarPrefixModuleRunAt`: the call of such a callee in the model
  of the closed calls of any module `P`, at a call table over which the typed closed calls of `P`
  refine under `ScalarHeapReady`, is a `FundefCallRunAt ScalarHeapReady` of its internal
  definition, the run a member call of a caller needs to keep `ScalarHeapReady`; and
  `scalarPrefixModuleRunAt_header`, its form at the call `let`s of `JoinCallStep.check` at the
  profile of the inline-closure header, which the kernel decides;
* `Closing.Input.CalleeEntryReady.scalarPrefixMemberCallRefines`: such a callee, at such a call
  table and over the header program of a caller of the same evaluation, refines its body from and
  to `ScalarHeapReady`
  (`MemberCallRefines ScalarHeapReady`): the claim of a member that the member calls of a caller
  ask (`BodyModule.checkMemberLet_sound`).

It holds for every input, caller, module, call table, primitives and call relation.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/- The invariant `ScalarHeapReady` is kept by the calls of `Header.closedCallsRefineAt_externLinks`
(`ScalarHeapReady.keepsPreserveTarget`). -/
example {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (checkedProgramInput : program.input = certified.program)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (runtime : Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    {P : List (Decl .impure)} {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (undeclared : ∀ d ∈ P, d.name ∉ Source.primNames) :
    CallsRefineAt ScalarHeapReady program runtime projectionIds P
      (fun name => links.lookup name) (Source.Model.prims.closeCalls P).call :=
  Header.closedCallsRefineAt_externLinks certified program checkedProgramInput header runtime
    projectionIds linked undeclared fun _ _ _ _ _ _ relation ready extension preservation =>
      ScalarHeapReady.keepsPreserveTarget relation extension preservation ready

/- At `ScalarHeapReady` and the call table of the links, it is the premise `refines` of
`BodyModule.checkExternLet_sound` at the primitives of the closed calls of `P`: an extern call
`let` that passes `BodyModule.checkExternLet` for a module of the links keeps a certified rest
certified. -/
example {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (checkedProgramInput : program.input = certified.program)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (runtime : Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    {P : List (Decl .impure)} {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (undeclared : ∀ d ∈ P, d.name ∉ Source.primNames)
    {profile :
      BodyProfile program runtime projectionIds runtimeHeader
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))}
    {module : BodyModule program fun name => links.lookup name} {index : Nat}
    {functions : Name → Option Clight.Function} {callee : GeneratedCallee program runtime}
    {shapes : CertiLean.Simulation.Concrete.Heap.ShapeContext}
    {claims : CertiLean.Simulation.Concrete.Heap.ClaimContext}
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked : module.checkExternLet profile P callee index shapes claims declaration next = true)
    (nextReady :
      ScalarShapedReady certified program runtime projectionIds P
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee shapes
        claims next) :
    ScalarShapedReady certified program runtime projectionIds P
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee shapes claims
      (.let declaration next) :=
  BodyModule.checkExternLet_sound
    (Header.closedCallsRefineAt_externLinks certified program checkedProgramInput header runtime
      projectionIds linked undeclared fun _ _ _ _ _ _ relation ready extension preservation =>
        ScalarHeapReady.keepsPreserveTarget relation extension preservation ready)
    checked nextReady

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap (ShapeContext ClaimContext)

namespace Closing

namespace Input

variable {input : Input}

/--
**The call of a callee with a prefix of join points and field reads keeps the scalar areas of the
heap.** For an input with `CalleeEntryReady`, evaluated with the inline-closure header (`inline`),
whose body has the facts `ScalarPrefixBody extraCheck` and is accepted by `ScalarPrefix.check` with
no leaf and the `let` check `extraCheck` alone (`prefixBody`), whose `let`s of `extraCheck` are
calls of `JoinCallStep` over the call table `functions` and the module `P` (`extraSound`): for every
primitives `primitives` whose literals refine (`literalRefinement`) with the little-endian byte
order (`littleEndian`) and every call relation `R` contained in the closed calls of `P` over them
(`closed`) whose typed calls refine under `ScalarHeapReady` (`calls`), a run of the body in the
model with the call relation `R` from the parameters bound to `arguments` is a
`ClightCallRunAt ScalarHeapReady` of `input.function`.
`JoinedCallee.scalarHeapCallRunAt_of_steps` at `CalleeEntryReady.scalarPrefixCallee`, with the
program and header facts of `CalleeEntryReady.scalarPrefixCallRefines_linked`. For every input.
-/
theorem CalleeEntryReady.scalarPrefixCallRunAt (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) {extraCheck : LetDecl .impure → Bool}
    {functions : Name → Option Clight.Function} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (littleEndian : primitives.byteOrder = .little)
    (extraSound : ∀ declaration, extraCheck declaration = true →
      JoinCallStep (input.headerProgram inline) primitives input.directContext
        input.function functions P declaration)
    (body : input.ScalarPrefixBody extraCheck (lineArity input.directContext))
    (prefixBody :
      ScalarPrefix.check input.directContext input.declaration.type (fun _ => false) extraCheck
        [] input.code = true)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.call Source.Model.enter Source.Model.leave name arguments state
          finalState result)
    (calls :
      CallsRefineAt ScalarHeapReady (input.headerProgram inline) (input.headerRuntime inline)
        Program.GeneratedMainInlineHeader.identifiers.projection P functions R)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (bound :
      bindParams (CertiLean.Runtime.model { primitives with call := R })
        input.declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped input.directContext entryState)
    (execution :
      Exec (CertiLean.Runtime.model { primitives with call := R }) JoinEnv.empty
        entryState input.code (.returned result bodyState)) :
    ClightCallRunAt ScalarHeapReady (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection input.function
      (GeneratedValueType · input.declaration.type) arguments state
      (Source.Model.leave state bodyState) result := by
  haveI := input.sameInput_headerProgram inline
  let callee := ready.scalarPrefixCallee body extraSound (fun _ call => .inl call.fap)
    (contextCoversGlobals_of_functionArity rfl) (input.headerProgram inline)
    (input.headerRuntime inline)
  let functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel (input.headerProgram inline) (input.headerRuntime inline))
        (clightContext := LP64ClightContext.context) callee.directContext
        callee.lowered.function := {
    code := callee.code
    lowered := callee.lowered
    continuation := .stop
    placement := callee.placement
    function_eq := rfl
    baseContext := callee.baseContext
    declaration := callee.declaration
    info := callee.info
    sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
    requireFunction := callee.functionInfo
    active := callee.active
    value_eq := callee.value
    emission := callee.functionEmission }
  let member :
      EmittedFunctionSectionMember input.resolved input.runtime callee.declaration
        callee.placement :=
    ⟨input.declaration_mem, callee.info, callee.context_eq, callee.functionInfo, callee.active,
      callee.value, callee.functionEmission⟩
  have boxHeader := Classical.choice input.headerCertificates.1
  obtain ⟨literalHeader⟩ := input.headerCertificates.2
  have compatibility :=
    programNatLiteralTargetCompatibilityAtDeclaration (declaration := input.declaration)
      input.programCertificate rfl rfl
  exact callee.scalarHeapCallRunAt_of_steps (certified := input.programCertificate)
    (functionDeclaration := input.declaration) ⟨rfl, rfl, functionNames⟩ boxHeader literalHeader
    (callee.jumpStructural input.valid.translationUnit.envelope.functionSection member
      (fun boxed => Nat.not_lt.mpr body.unboxed boxed.1) body.nonvoid)
    compatibility ⟨rfl⟩ literalRefinement
    (GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram input.programCertificate
      [] (input.inlineHeader_build_eq inline))
    rfl (GetterMembers.ofProgram input.programCertificate [] (input.inlineHeader_build_eq inline))
    functionNames littleEndian closed calls
    (letCheck := fun declaration => extraCheck declaration || ScalarPrefix.readCheck declaration)
    (fun declaration accepted =>
      ((Bool.or_eq_true _ _).mp accepted).imp (extraSound declaration) id)
    (ScalarPrefix.joinBodyCheck_of_check (fun _ accepted => by simp [accepted])
      (fun _ read => by simp [read]) [] _ prefixBody)
    bound typed execution

/- `CalleeEntryReady.scalarPrefixCallRunAt` at the call relation of the primitives of the source
model and the linked header externs: every primitive step is a closed call
(`Source.closedCall_prim`) and the externs refine under `ScalarHeapReady`
(`Header.callsRefineAt_externLinks`). -/
example (ready : input.CalleeEntryReady) (inline : input.inlineClosure = true)
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {extraCheck : LetDecl .impure → Bool}
    (extraSound : ∀ declaration, extraCheck declaration = true →
      JoinCallStep (input.headerProgram inline) Source.Model.prims input.directContext
        input.function (fun name => links.lookup name) [input.declaration] declaration)
    (body : input.ScalarPrefixBody extraCheck (lineArity input.directContext))
    (prefixBody :
      ScalarPrefix.check input.directContext input.declaration.type (fun _ => false) extraCheck
        [] input.code = true)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (bound :
      bindParams (CertiLean.Runtime.model { Source.Model.prims with call := Source.Model.prim })
        input.declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped input.directContext entryState)
    (execution :
      Exec (CertiLean.Runtime.model { Source.Model.prims with call := Source.Model.prim })
        JoinEnv.empty entryState input.code (.returned result bodyState)) :
    ClightCallRunAt ScalarHeapReady (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection input.function
      (GeneratedValueType · input.declaration.type) arguments state
      (Source.Model.leave state bodyState) result := by
  obtain ⟨literalHeader⟩ := input.headerCertificates.2
  exact ready.scalarPrefixCallRunAt inline (fun _ _ _ _ evaluation => evaluation) rfl extraSound
    body prefixBody (fun _ _ _ _ _ call => Source.closedCall_prim call)
    (Header.callsRefineAt_externLinks input.programCertificate (input.headerProgram inline) rfl
      literalHeader (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection linked
      (fun _ member => (List.mem_singleton.mp member) ▸ ready.notExtern)
      (fun _ _ _ _ _ _ relation ready extension preservation =>
        ScalarHeapReady.keepsPreserveTarget relation extension preservation ready))
    bound typed execution

/--
**The call of a callee with a prefix of join points and field reads in a module keeps the scalar
areas of the heap.** `CalleeEntryReady.scalarPrefixCallRunAt` at the closed calls of a module `P`
over the modeled externs, for a call table `functions` over which the typed closed calls of `P`
refine under `ScalarHeapReady` (`calls`) and a body whose call `let`s are calls of
`JoinCallStep` over `functions` and `P` (`extraSound`): for arguments with the parameter types of
the declaration (`typedArguments`), every binding of the parameters in the frame
`Source.Model.enter state` and every run of the body, both in the model of
`Source.Model.prims.closeCalls P`, give a `FundefCallRunAt ScalarHeapReady` of the internal
definition of `input.function`: from every caller world, state and memory with `ScalarHeapReady`
to the return, with `ScalarHeapReady` again. The entry state is typed by
`SourceStateTyped.of_bindParams`, and `ClightCallRunAt.fundefCallRunAt` gives the run of the
definition. The calls refine over the lookup of header-row and conversion links when no name of
`P` is a modeled extern (`Input.closedCallsRefineAt_links`), and over the functions of members
with member claims (`MemberCallRefinesWith.callsRefineAt`). The declaration of `input` need not be
one of `P`. For every input, module and call table.
-/
theorem CalleeEntryReady.scalarPrefixModuleRunAt (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) {functions : Name → Option Clight.Function}
    {P : List (Decl .impure)}
    (calls :
      CallsRefineAt ScalarHeapReady (input.headerProgram inline) (input.headerRuntime inline)
        Program.GeneratedMainInlineHeader.identifiers.projection P functions
        (Source.Model.prims.closeCalls P).call)
    {extraCheck : LetDecl .impure → Bool}
    (extraSound : ∀ declaration, extraCheck declaration = true →
      JoinCallStep (input.headerProgram inline)
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) input.directContext
        input.function functions P declaration)
    (body : input.ScalarPrefixBody extraCheck (lineArity input.directContext))
    (prefixBody :
      ScalarPrefix.check input.directContext input.declaration.type (fun _ => false) extraCheck
        [] input.code = true)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typedArguments : ParametersTyped input.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls P))
        input.declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls P)) JoinEnv.empty
        entryState input.code (.returned result bodyState)) :
    FundefCallRunAt ScalarHeapReady (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection (.internal input.function)
      (input.function.parameters.map Prod.snd) (GeneratedValueType · input.declaration.type)
      arguments state (Source.Model.leave state bodyState) result := by
  haveI := input.sameInput_headerProgram inline
  have parameterTypes := (ready.scalarPrefixCallee body extraSound (fun _ call => .inl call.fap)
    (contextCoversGlobals_of_functionArity rfl) (input.headerProgram inline)
    (input.headerRuntime inline)).parameterTypes
  exact ClightCallRunAt.fundefCallRunAt
    (ready.scalarPrefixCallRunAt inline (fun _ _ _ _ evaluation => evaluation) rfl extraSound
      body prefixBody (R := (Source.Model.prims.closeCalls P).call) (fun _ _ _ _ _ call => call)
      calls bound
      (SourceStateTyped.of_bindParams parameterTypes typedArguments
        (SourceStateTyped.enter input.directContext state) bound)
      execution)

/-- `CalleeEntryReady.scalarPrefixModuleRunAt` with the call `let`s of `JoinCallStep.check` at
the profile `BodyProfile.header` of the build of the inline-closure header at the arities of `P`
over a call table `module` over `functions`: the form certify uses, whose kernel decides the body
check. For every such input, module, call table and body. -/
theorem CalleeEntryReady.scalarPrefixModuleRunAt_header (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) {functions : Name → Option Clight.Function}
    {P : List (Decl .impure)}
    (calls :
      CallsRefineAt ScalarHeapReady (input.headerProgram inline) (input.headerRuntime inline)
        Program.GeneratedMainInlineHeader.identifiers.projection P functions
        (Source.Model.prims.closeCalls P).call)
    (module : BodyModule (input.headerProgram inline) functions)
    (body :
      input.ScalarPrefixBody
        (JoinCallStep.check
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls P))
          module P input.directContext input.function)
        (lineArity input.directContext))
    (prefixBody :
      ScalarPrefix.check input.directContext input.declaration.type (fun _ => false)
        (JoinCallStep.check
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls P))
          module P input.directContext input.function)
        [] input.code = true)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typedArguments : ParametersTyped input.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls P))
        input.declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls P)) JoinEnv.empty
        entryState input.code (.returned result bodyState)) :
    FundefCallRunAt ScalarHeapReady (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection (.internal input.function)
      (input.function.parameters.map Prod.snd) (GeneratedValueType · input.declaration.type)
      arguments state (Source.Model.leave state bodyState) result :=
  ready.scalarPrefixModuleRunAt inline calls (fun _ => JoinCallStep.check_sound) body prefixBody
    typedArguments bound execution

/- `CalleeEntryReady.scalarPrefixModuleRunAt` at the module `[input.declaration]`, whose name is
no modeled extern (`CalleeEntryReady.notExtern`), over the lookup of header-row and conversion
links (`Input.closedCallsRefineAt_links`). -/
example (ready : input.CalleeEntryReady) (inline : input.inlineClosure = true)
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {extraCheck : LetDecl .impure → Bool}
    (extraSound : ∀ declaration, extraCheck declaration = true →
      JoinCallStep (input.headerProgram inline)
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        input.directContext input.function (fun name => links.lookup name) [input.declaration]
        declaration)
    (body : input.ScalarPrefixBody extraCheck (lineArity input.directContext))
    (prefixBody :
      ScalarPrefix.check input.directContext input.declaration.type (fun _ => false) extraCheck
        [] input.code = true)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typedArguments : ParametersTyped input.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls [input.declaration]))
        input.declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [input.declaration]))
        JoinEnv.empty entryState input.code (.returned result bodyState)) :
    FundefCallRunAt ScalarHeapReady (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection (.internal input.function)
      (input.function.parameters.map Prod.snd) (GeneratedValueType · input.declaration.type)
      arguments state (Source.Model.leave state bodyState) result :=
  ready.scalarPrefixModuleRunAt inline
    (input.closedCallsRefineAt_links inline
      (fun _ member => (List.mem_singleton.mp member) ▸ ready.notExtern) linked)
    extraSound body prefixBody typedArguments bound execution

/--
**The member claim of a callee with a prefix of join points and field reads.** Let `input` be an
input evaluated with the inline-closure header (`inline`) whose header program is that of a caller
`caller` (`sameProgram`: two inputs of one evaluation, which differ in the index of the function
alone), with the premises of `CalleeEntryReady.scalarPrefixModuleRunAt` over a module `P` and a
call table `functions` over which its typed closed calls refine under `ScalarHeapReady` (`calls`).
Then the Clight function of `input` refines its body in the model of the closed calls of `P` over
the top-half primitives from and to `ScalarHeapReady`, over the header program and runtime of the
caller (`MemberCallRefines ScalarHeapReady`), at every shape context `shapes` and claim context
`claims`: the run asks only for arguments with the parameter types. This is the premise `refines`
of `BodyModule.checkMemberLet_sound` at such a member, and a member claim of
`MemberCallRefinesWith.callsRefineAt` for the members that call it. For every input, caller,
module and call table.
-/
theorem CalleeEntryReady.scalarPrefixMemberCallRefines (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) {caller : Input}
    (callerInline : caller.inlineClosure = true)
    (sameProgram : input.headerProgram inline = caller.headerProgram callerInline)
    {functions : Name → Option Clight.Function} {P : List (Decl .impure)}
    (calls :
      CallsRefineAt ScalarHeapReady (input.headerProgram inline) (input.headerRuntime inline)
        Program.GeneratedMainInlineHeader.identifiers.projection P functions
        (Source.Model.prims.closeCalls P).call)
    {extraCheck : LetDecl .impure → Bool}
    (extraSound : ∀ declaration, extraCheck declaration = true →
      JoinCallStep (input.headerProgram inline)
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) input.directContext
        input.function functions P declaration)
    (body : input.ScalarPrefixBody extraCheck (lineArity input.directContext))
    (prefixBody :
      ScalarPrefix.check input.directContext input.declaration.type (fun _ => false) extraCheck
        [] input.code = true)
    (shapes : ShapeContext) (claims : ClaimContext) :
    MemberCallRefines ScalarHeapReady (caller.headerProgram callerInline)
      (caller.headerRuntime callerInline) Program.GeneratedMainInlineHeader.identifiers.projection
      Source.Model.prims shapes claims P input.function input.declaration input.code := by
  intro arguments state entryState bodyState result typedArguments _ _ _ bound execution
  have run := ready.scalarPrefixModuleRunAt inline calls extraSound body prefixBody typedArguments
    bound execution
  unfold Input.headerRuntime at run ⊢
  rw [sameProgram] at run
  exact run

/- The premise `sameProgram` of `CalleeEntryReady.scalarPrefixMemberCallRefines` holds by `rfl`
for the inputs of one evaluation at any two indices. -/
example (inline : input.inlineClosure = true) (index : Nat)
    (index_lt : index < input.evaluation.definitions.length) :
    ({ input with index, index_lt } : Input).headerProgram inline = input.headerProgram inline :=
  rfl

end Input

end Closing

end CertiLean.EndToEnd

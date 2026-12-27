/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Module
public import CertiLean.EndToEnd.Closing.Shaped
public import CertiLean.EndToEnd.Closing.Shaped.Linked
public import CertiLean.Simulation.Concrete.Body.Scalar.ShapedCall
public import CertiLean.Simulation.Concrete.Body.Scalar.ShapedValidate
public import CertiLean.Simulation.Contract.Call

/-!
# The closing theorems for a body with scalar and `size_t` field reads

Over the checked program of an input evaluated with the inline-closure header
(`Input.headerProgram`), the scalar getters `lean_ctor_get_<T>` and `lean_ctor_get_usize` of the
header are in the program (`GetterMembers.ofProgram`), so one kernel evaluation of
`BodyModule.validateScalarShaped` with the profile `BodyProfile.header`, the empty call table and
the object-tag layer `ObjectTagLayer.header` certifies the body
(`BodyModule.validateScalarShaped_sound`), and `ScalarShapedReady.scalarShapedCallRefines` closes
it in the model of the closed calls of the declaration, or of a module of ready callees:

* `Input.scalarShapedCallRefines_of_memberCalls`: for every generated callee with the base
  context, declaration, body and lowering of the input, at every module and with the calls of its
  members (`MemberCalls`, the `memberLet` and `memberTail` nodes of the witness);
* `Input.scalarShapedCallRefines_of_validateScalarShaped`: the same at the module of the
  declaration, with no calls of members;
* `Input.scalarShapedModuleCallRefines_of_validateScalarShaped`: the same on the module route, in
  the model of the closed calls of a module of ready callees (`ScalarShapedReady.moduleCallRefines`);
* `Input.scalarShapedCallRefines_of_memberCalls_linked`: the first with a call table over a list
  of links to header-row functions and conversions (`Header.ExternLink`), at every module of which
  no declaration is a modeled extern, whose closed calls refine over the links
  (`Header.closedCallsRefineWith_externLinks`), and from and to `ScalarHeapReady`
  (`Input.closedCallsRefineAt_links`), the refinement that the `externCall` nodes of the witness
  ask;
* `Input.scalarShapedCallRefines_of_validateScalarShaped_linked`: the same at the module of the
  declaration, with no calls of members.

`Header.closedCallsRefineAt_externLinks` is the refinement over the links under every invariant
that a block-preserving call keeps, for every module none of whose names is a modeled extern.

The claim is `ScalarShapedCallRefines` (compiler IR → C refinement) of the input's Clight function, from typed
arguments with the parameter shapes of the shape context and the parameter claims of the claim
context,
from every caller memory that relates the scalar and `size_t` areas of the constructor objects of
the source heap (`ScalarHeapReady`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

/-- The checked program of a complete LP64 certificate over the replacement runtime header built
by `InlineRuntimeHeaderClight.build` contains the Clight1 scalar getters
(`GetterMembers.ofHeaderBoundary` at the inline boundary certificate of the build). -/
theorem GetterMembers.ofProgram
    {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary} {main : Clight.Ident}
    (certificate :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    (imports : List String)
    (headerBuilt : InlineRuntimeHeaderClight.build LP64ClightContext.context imports = .ok header) :
    GetterMembers (certificate.lp64_headerCheckedProgram imports headerBuilt) :=
  GetterMembers.ofHeaderBoundary certificate rfl
    (InlineRuntimeHeaderClight.inlineBoundaryCertificate_of_build LP64ClightContext.context imports
      header Laws.GeneratedMain.Clight1Execution.ids
      Program.GeneratedMainInlineHeader.identifiers_eq
      Program.GeneratedMainInlineHeader.pointerBits_eq
      Program.GeneratedMainInlineHeader.leanObjectType_eq headerBuilt)

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC.Simulation

/--
**The closed calls of a module refine over the links under every invariant that a
block-preserving call keeps.** For a module `P` none of whose names is a modeled extern
(`undeclared`), the closed calls of `P` over the modeled externs refine over the lookup of a list
`links` of header-row and conversion links (`linked`) under an invariant `good` (`CallsRefineAt`),
for every `good` that a call keeping the source state and every existing block keeps (`keeps`): a
closed call of a linked name is an extern step (`Source.closedCall_cases`), which refines by
`Header.callsRefineAt_externLinks`, and the name of a declaration of `P` maps no function, since a
linked name is a modeled extern (`Header.ExternLink.mem_primNames`). For every module, list of
links and invariant.
-/
theorem Header.closedCallsRefineAt_externLinks
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {moduleName : Name} {declarationNames : Array Name} {output : String}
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
    (keeps : ∀ ⦃state : CertiLean.Runtime.State⦄ ⦃reserved : Block → Prop⦄
      ⦃allocation laterAllocation : BlockAllocation⦄ ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory) :
    CallsRefineAt good program runtime projectionIds P (fun name => links.lookup name)
      (Source.Model.prims.closeCalls P).call := by
  intro name arguments state finalState result call function mapped
  rcases Source.closedCall_cases call.2 with primitive | ⟨d, member, rfl, -⟩
  · exact Header.callsRefineAt_externLinks certified program checkedProgramInput header runtime
      projectionIds linked undeclared keeps name arguments state finalState result
      ⟨call.1, primitive⟩ function mapped
  · obtain ⟨before, after, rfl, -⟩ := List.lookup_eq_some_iff.1 mapped
    exact absurd (Header.ExternLink.mem_primNames
      (linked (_, function) (List.mem_append_right before List.mem_cons_self)))
      (undeclared d member)

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap (ShapeContext ClaimContext)

namespace Closing

namespace Input

/--
**The closing theorem of a body with scalar and `size_t` field reads and calls of members (claim
compiler IR → C refinement), at `counted`.** For an input evaluated with the inline-closure header (`inline`), a module
`P` and calls of members `memberCalls` of `P` over the top-half primitives with the partial
applications at the arities of `P` (`MemberCalls … counted`, or none), every generated callee over
`input.headerProgram inline` and `input.headerRuntime inline` with the base context, declaration,
body and lowering of the input, every shape context `shapes`, claim context `claims` and witness
`witness` that passes `BodyModule.validateScalarShaped counted` for the profile `BodyProfile.header`
at the arities of `P`, the empty call table, the object-tag layer `ObjectTagLayer.header`, the
scalar getters of the header (`GetterMembers.ofProgram`), the module `P`, no shaped calls and the
calls of members `memberCalls` (`checked`), the Clight function of the input refines its body in the
model of the closed calls of `P` over the top-half primitives, from every caller memory with
`ScalarCallReady counted` (`ScalarShapedCallRefinesWith … counted` at `P`, by
`ScalarShapedReady.scalarShapedCallRefines`). The declaration of `input` need not be one of `P`.
-/
theorem scalarShapedCallRefinesWith_of_memberCalls (input : Input)
    (inline : input.inlineClosure = true) {P : List (Decl .impure)} {shapes : ShapeContext}
    {claims : ClaimContext} {counted : Bool}
    (memberCalls :
      Option
        (MemberCalls (input.headerProgram inline) (input.headerRuntime inline)
          Program.GeneratedMainInlineHeader.identifiers.projection P
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) claims counted))
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : callee.declaration = input.declaration)
    (code_eq : callee.code = input.code)
    (lowered_eq : callee.lowered = input.lowered) {witness : ScalarShapedWitness}
    (checked :
      BodyModule.validateScalarShaped counted
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls P))
          ({} : BodyModule (input.headerProgram inline) (fun _ => none))
          (some (ObjectTagLayer.header input.programCertificate []
            (input.inlineHeader_build_eq inline) (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          (some ⟨GetterMembers.ofProgram input.programCertificate []
            (input.inlineHeader_build_eq inline)⟩)
          shapes claims P none memberCalls none callee witness input.code = true) :
    ScalarShapedCallRefinesWith (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes claims
      counted P input.function input.declaration input.code := by
  have ready := BodyModule.validateScalarShaped_sound (certified := input.programCertificate)
    witness input.code checked
  rw [← code_eq] at ready
  have claim := ScalarShapedReady.scalarShapedCallRefines callee rfl baseContext_eq ready
  rw [declaration_eq, code_eq, lowered_eq] at claim
  exact claim

/-- `scalarShapedCallRefinesWith_of_memberCalls` at `counted = false`: the claim
`ScalarShapedCallRefines`, from every caller memory with `ScalarHeapReady`. -/
theorem scalarShapedCallRefines_of_memberCalls (input : Input)
    (inline : input.inlineClosure = true) {P : List (Decl .impure)} {shapes : ShapeContext}
    {claims : ClaimContext}
    (memberCalls :
      Option
        (MemberCalls (input.headerProgram inline) (input.headerRuntime inline)
          Program.GeneratedMainInlineHeader.identifiers.projection P
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) claims false))
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : callee.declaration = input.declaration)
    (code_eq : callee.code = input.code)
    (lowered_eq : callee.lowered = input.lowered) {witness : ScalarShapedWitness}
    (checked :
      BodyModule.validateScalarShaped false
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls P))
          ({} : BodyModule (input.headerProgram inline) (fun _ => none))
          (some (ObjectTagLayer.header input.programCertificate []
            (input.inlineHeader_build_eq inline) (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          (some ⟨GetterMembers.ofProgram input.programCertificate []
            (input.inlineHeader_build_eq inline)⟩)
          shapes claims P none memberCalls none callee witness input.code = true) :
    ScalarShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes claims
      P input.function input.declaration input.code :=
  scalarShapedCallRefinesWith_of_memberCalls input inline memberCalls callee baseContext_eq
    declaration_eq code_eq lowered_eq checked

/--
**The closing theorem of a call-free body with scalar and `size_t` field reads (compiler IR → C refinement).**
For an input evaluated with the inline-closure header (`inline`), every generated callee over
`input.headerProgram inline` and `input.headerRuntime inline` with the base context, declaration,
body and lowering of the input, every shape context `shapes`, claim context `claims` and witness `witness` that
passes `BodyModule.validateScalarShaped` for the profile `BodyProfile.header` at the arities of
`[input.declaration]`, the empty call table, the object-tag layer `ObjectTagLayer.header`, the
scalar getters of the header (`GetterMembers.ofProgram`), the module `[input.declaration]`, no
shaped calls and no calls of members (`checked`), the Clight function of the input refines its
body in the model of the closed calls of the declaration over the top-half primitives, from every
caller memory with `ScalarHeapReady` (`ScalarShapedCallRefines`).
-/
theorem scalarShapedCallRefines_of_validateScalarShaped (input : Input)
    (inline : input.inlineClosure = true) {shapes : ShapeContext} {claims : ClaimContext}
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : callee.declaration = input.declaration)
    (code_eq : callee.code = input.code)
    (lowered_eq : callee.lowered = input.lowered) {witness : ScalarShapedWitness}
    (checked :
      BodyModule.validateScalarShaped false
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls [input.declaration]))
          ({} : BodyModule (input.headerProgram inline) (fun _ => none))
          (some (ObjectTagLayer.header input.programCertificate []
            (input.inlineHeader_build_eq inline) (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          (some ⟨GetterMembers.ofProgram input.programCertificate []
            (input.inlineHeader_build_eq inline)⟩)
          shapes claims [input.declaration] none none none callee witness input.code = true) :
    ScalarShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes claims
      [input.declaration] input.function input.declaration input.code :=
  scalarShapedCallRefines_of_memberCalls input inline none callee baseContext_eq declaration_eq
    code_eq lowered_eq checked

/--
**The closing theorem of a body with scalar and `size_t` field reads on the module route (claim
compiler IR → C refinement).** Let `input` be an input evaluated with the inline-closure header (`inline`), and
`members` inputs of C definitions whose certificates are that of `input`, each a `ReadyCallee` of
the module `members.map Input.declaration` at the function map `moduleFunctions members` over
`input.headerProgram inline` and `input.headerRuntime inline` (`callees`), none named by a modeled
extern (`notExtern`): the premises of `shapedModuleCallRefines_of_validateShaped`, in its order.
For every generated callee with the base context, declaration, body and lowering of the input,
every shape context `shapes`, claim context `claims`, call table `module` over `moduleFunctions members` and witness
`witness` that passes `BodyModule.validateScalarShaped` for the profile `BodyProfile.header` at
the arities of the module, the object-tag layer `ObjectTagLayer.header`, the scalar getters of the
header (`GetterMembers.ofProgram`), the module, no shaped calls and no calls of members
(`checked`), the Clight function of the input refines its body in the model of the closed calls
of the members over the top-half primitives, from every caller memory with `ScalarHeapReady`
(`ScalarShapedCallRefines` at `members.map Input.declaration`, by
`ScalarShapedReady.moduleCallRefines`). The declaration of `input` need not be one of the
members.
-/
theorem scalarShapedModuleCallRefines_of_validateScalarShaped (input : Input)
    (inline : input.inlineClosure = true) {members : List Input}
    (callees :
      ∀ member ∈ members,
        Nonempty
          (ReadyCallee input.programCertificate (input.headerProgram inline)
            (input.headerRuntime inline) Program.GeneratedMainInlineHeader.identifiers.projection
            (members.map Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            (moduleFunctions members) member.declaration))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {shapes : ShapeContext} {claims : ClaimContext}
    (module : BodyModule (input.headerProgram inline) (moduleFunctions members))
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : callee.declaration = input.declaration)
    (code_eq : callee.code = input.code)
    (lowered_eq : callee.lowered = input.lowered) {witness : ScalarShapedWitness}
    (checked :
      BodyModule.validateScalarShaped false
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls (members.map Input.declaration)))
          module
          (some (ObjectTagLayer.header input.programCertificate []
            (input.inlineHeader_build_eq inline) (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          (some ⟨GetterMembers.ofProgram input.programCertificate []
            (input.inlineHeader_build_eq inline)⟩)
          shapes claims (members.map Input.declaration) none none none callee
            witness input.code = true) :
    ScalarShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes claims
      (members.map Input.declaration) input.function input.declaration input.code := by
  have ready := BodyModule.validateScalarShaped_sound (certified := input.programCertificate)
    witness input.code checked
  rw [← code_eq] at ready
  have claim := ScalarShapedReady.moduleCallRefines callee rfl baseContext_eq
    (fun declaration declarationMem => Classical.choice (by
      obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
      exact callees other otherMem))
    (primsCall_outside fun d declarationMem => by
      obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
      exact notExtern other otherMem)
    (CallsRefine.of_eq_none fun _ _ _ _ _ primitive =>
      moduleFunctions_eq_none_of_mem_primNames notExtern
        (Source.Model.Prim.mem_primNames primitive))
    ready
  rw [declaration_eq, code_eq, lowered_eq] at claim
  exact claim

/--
**The closed calls of a module refine over the links from and to `ScalarHeapReady`.** For an
input evaluated with the inline-closure header (`inline`), a module `P` of which no declaration is
an extern of the source model (`notExtern`) and a list `links` of names and functions with
`Header.ExternLink` of each (`linked`), the closed calls of `P` over the top-half primitives with
the partial applications at the arities of `P` refine over the lookup of `links` under
`ScalarHeapReady` (`CallsRefineAt`): `Header.closedCallsRefineAt_externLinks` at the header
certificate of the input, since a call that keeps the source state and every existing block keeps
`ScalarHeapReady` (`ScalarHeapReady.keepsPreserveTarget`). It is the refinement that the
`externCall` nodes of `BodyModule.validateScalarShaped` ask. For every input, module and list of
links.
-/
theorem closedCallsRefineAt_links (input : Input) (inline : input.inlineClosure = true)
    {P : List (Decl .impure)} (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) :
    CallsRefineAt ScalarHeapReady (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection P (fun name => links.lookup name)
      (Source.closedCall
        (rt := CertiLean.Runtime.model
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
        Source.Model.leave) := by
  obtain ⟨header⟩ := input.headerCertificates.2
  exact Header.closedCallsRefineAt_externLinks input.programCertificate
    (input.headerProgram inline) rfl header (input.headerRuntime inline)
    Program.GeneratedMainInlineHeader.identifiers.projection linked notExtern
    fun _ _ _ _ _ _ relation ready extension preservation =>
      ScalarHeapReady.keepsPreserveTarget relation extension preservation ready

/--
**The closing theorem of a body with scalar and `size_t` field reads, calls of header-table
functions and calls of members (compiler IR → C refinement).** `scalarShapedCallRefines_of_memberCalls` with
the call table `table` over the lookup of a list `links` of names and functions linked to the
table bodies of their names or of their narrow conversions, or to the header's conversions of
`USize` and `UInt64` (`linked`, `Header.ExternLink`), for a module `P` of which no declaration is
an extern of the source model (`notExtern`): every witness that passes
`BodyModule.validateScalarShaped` for the profile `BodyProfile.header` at the arities of `P`, the
call table `table`, the object-tag layer `ObjectTagLayer.header`, the scalar getters of the header,
the module `P`, no shaped calls, the calls of members `memberCalls` and the refinement of the
closed calls of `P` over the links from and to `ScalarHeapReady` (`closedCallsRefineAt_links`, for
the `externCall` nodes) (`checked`) gives `ScalarShapedCallRefines` of the input's Clight function
at `P`, by `ScalarShapedReady.closedCallRun` with `Header.closedCallsRefineWith_externLinks`. The
declaration of `input` need not be one of `P`.
-/
theorem scalarShapedCallRefines_of_memberCalls_linked (input : Input)
    (inline : input.inlineClosure = true) {P : List (Decl .impure)} {shapes : ShapeContext}
    {claims : ClaimContext} (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (table : BodyModule (input.headerProgram inline) (fun name => links.lookup name))
    (memberCalls :
      Option
        (MemberCalls (input.headerProgram inline) (input.headerRuntime inline)
          Program.GeneratedMainInlineHeader.identifiers.projection P
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) claims false))
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : callee.declaration = input.declaration)
    (code_eq : callee.code = input.code)
    (lowered_eq : callee.lowered = input.lowered) {witness : ScalarShapedWitness}
    (checked :
      BodyModule.validateScalarShaped false
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls P))
          table
          (some (ObjectTagLayer.header input.programCertificate []
            (input.inlineHeader_build_eq inline) (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          (some ⟨GetterMembers.ofProgram input.programCertificate []
            (input.inlineHeader_build_eq inline)⟩)
          shapes claims P none memberCalls
          (some ⟨input.closedCallsRefineAt_links inline notExtern linked⟩) callee witness
          input.code = true) :
    ScalarShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes claims
      P input.function input.declaration input.code := by
  have ready := BodyModule.validateScalarShaped_sound (certified := input.programCertificate)
    witness input.code checked
  rw [← code_eq] at ready
  obtain ⟨header⟩ := input.headerCertificates.2
  have refined := Header.closedCallsRefineWith_externLinks linked notExtern
    (Header.callsRefine_externLinks input.programCertificate (input.headerProgram inline) rfl
      header (input.headerRuntime inline) Program.GeneratedMainInlineHeader.identifiers.projection
      linked notExtern)
  have entries := CallsRefineWith.entries_of_unmapped
    (Header.lookup_eq_none_of_externLinks linked notExtern) refined
  have claim :
      ScalarShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
        Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes claims
        P callee.lowered.function callee.declaration callee.code :=
    fun _ _ _ _ _ typedArguments shaped claimed bound execution =>
      ReadyCallRun.of_heapBelowNext fun below =>
      ScalarShapedReady.closedCallRun callee rfl baseContext_eq ready refined entries typedArguments
        shaped claimed below bound execution
  rw [declaration_eq, code_eq, lowered_eq] at claim
  exact claim

/--
**The closing theorem of a body with scalar and `size_t` field reads and calls of header-table
functions (compiler IR → C refinement).** `scalarShapedCallRefines_of_memberCalls_linked` at the module
`[input.declaration]`, for a declaration that is not an extern of the source model
(`notExtern`), with no calls of members: every witness that passes
`BodyModule.validateScalarShaped` for the profile `BodyProfile.header`, the call table `table`
over the lookup of the links `links` (`linked`, `Header.ExternLink`), the object-tag layer
`ObjectTagLayer.header`, the scalar getters of the header, the module `[input.declaration]`, no
shaped calls, no calls of members and the refinement of its closed calls over the links from and
to `ScalarHeapReady` (`checked`) gives `ScalarShapedCallRefines` of the input's Clight function at
`[input.declaration]`.
-/
theorem scalarShapedCallRefines_of_validateScalarShaped_linked (input : Input)
    (inline : input.inlineClosure = true) {shapes : ShapeContext} {claims : ClaimContext}
    (notExtern : input.declaration.name ∉ Source.primNames)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (table : BodyModule (input.headerProgram inline) (fun name => links.lookup name))
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : callee.declaration = input.declaration)
    (code_eq : callee.code = input.code)
    (lowered_eq : callee.lowered = input.lowered) {witness : ScalarShapedWitness}
    (checked :
      BodyModule.validateScalarShaped false
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls [input.declaration]))
          table
          (some (ObjectTagLayer.header input.programCertificate []
            (input.inlineHeader_build_eq inline) (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          (some ⟨GetterMembers.ofProgram input.programCertificate []
            (input.inlineHeader_build_eq inline)⟩)
          shapes claims [input.declaration] none none
          (some ⟨input.closedCallsRefineAt_links inline
            (fun _ member => List.mem_singleton.1 member ▸ notExtern) linked⟩)
          callee witness input.code = true) :
    ScalarShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes claims
      [input.declaration] input.function input.declaration input.code :=
  scalarShapedCallRefines_of_memberCalls_linked input inline
    (fun _ member => List.mem_singleton.1 member ▸ notExtern) links linked table none callee
    baseContext_eq declaration_eq code_eq lowered_eq checked

end Input

end Closing

end CertiLean.EndToEnd

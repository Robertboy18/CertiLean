/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Shaped

/-!
# The closing theorem for a body with object `cases` and calls of header-table functions

`ShapedBodyReady.linkedCallRefines` is `ShapedBodyReady.shapedCallRefines` for a body certified
with a call table over the functions of a list `links` of extern names with Clight functions, each
the function of the table body of its name, the table body of a narrow conversion `UInt8.toNat`,
`UInt16.toNat` or `UInt32.toNat`, or the header's `lean_usize_to_nat` for `USize.toNat` and its
alias `USize.toBitVec`,
or the body of `lean_uint64_to_nat` for `UInt64.toNat` and its alias `UInt64.toBitVec`
(`Header.ExternLink`), such as the functions of `lean.h` that the lowered
file defines: the closed calls of the declaration refine over the lookup of `links` because a call
of a linked name is a header-row or conversion step (`Header.callsRefine_externLinks`) and the
declaration's own name, which is no modeled extern, maps no function. So the arms of an object
`cases` may call header-table externs (`ShapedBodyReadyWith.externCall`).

`Closing.Input.shapedCallRefines_of_validateShaped_linked` states it for every generated callee
with the base context, declaration, body and lowering of an input, from one kernel evaluation of
`BodyModule.validateShaped` with a call table over the lookup of `links`; `certilean` applies
it at the generated callee of an input of the callee route or of the line route
(`Tactic.Certify.Shaped`).

The claim is `ShapedCallRefines` (compiler IR → C refinement), as for the empty call table.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/--
**The closed calls of a module refine over a list of header-row and conversion links, at every run
predicate.** For a list `links` of names and Clight functions with `Header.ExternLink` of each
(`linked`), a module `P` of which no declaration is a modeled extern (`undeclared`) and a run
predicate `run` at which the typed calls of the modeled externs refine over the lookup of `links`
(`primitive`), the typed closed calls of `P` over the modeled externs refine there too: a closed
call is an extern step or a run of the body of a declaration of `P` (`Source.closedCall_cases`),
and the name of such a declaration maps no function, since a linked name is a modeled extern
(`Header.ExternLink.mem_primNames`). It holds for every module and run predicate.
-/
theorem Header.closedCallsRefineWith_externLinks
    {run :
      Name → Clight.Function → (CertiLean.Runtime.Value → Prop) → List CertiLean.Runtime.Value →
        CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {P : List (Decl .impure)} {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (undeclared : ∀ d ∈ P, d.name ∉ Source.primNames)
    (primitive : CallsRefineWith run P (fun name => links.lookup name) Source.Model.prim) :
    CallsRefineWith run P (fun name => links.lookup name)
      (Source.Model.prims.closeCalls P).call := by
  intro name arguments state finalState result call function mapped
  rcases Source.closedCall_cases call.2 with step | ⟨d, member, rfl, -⟩
  · exact primitive name arguments state finalState result ⟨call.1, step⟩ function mapped
  · obtain ⟨before, after, rfl, -⟩ := List.lookup_eq_some_iff.1 mapped
    exact absurd (Header.ExternLink.mem_primNames
      (linked (_, function) (List.mem_append_right before List.mem_cons_self)))
      (undeclared d member)

/--
**The closed calls of a declaration refine over a list of header-row and conversion links.** For
the program `program` of a certificate `certified` (`checkedProgramInput`) and its literal header
`header`, a list `links` of names and Clight functions with `Header.ExternLink` of each
(`linked`) and a declaration that is no modeled extern (`undeclared`), the closed calls of the
module `[declaration]` over the modeled externs refine over the lookup of `links`
(`Header.closedCallsRefineWith_externLinks` at `Header.callsRefine_externLinks`).
-/
theorem Header.closedCallsRefine_externLinks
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
    {declaration : Decl .impure} {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (undeclared : declaration.name ∉ Source.primNames) :
    CallsRefine program runtime projectionIds [declaration] (fun name => links.lookup name)
      (Source.Model.prims.closeCalls [declaration]).call :=
  have undeclaredAll : ∀ d ∈ [declaration], d.name ∉ Source.primNames := fun _ member =>
    List.mem_singleton.1 member ▸ undeclared
  Header.closedCallsRefineWith_externLinks linked undeclaredAll
    (Header.callsRefine_externLinks certified program checkedProgramInput header runtime
      projectionIds linked undeclaredAll)

namespace ShapedBodyReady

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {shapes : ShapeContext}

/--
**The claim of a body with object `cases` and calls of header-table functions (compiler IR → C refinement).**
For the literal header `header` of the certificate, a list `links` of names and Clight functions
in which each function is the function of the table body of its name over an injective naming, the
table body of a narrow conversion `UInt8.toNat`, `UInt16.toNat` or `UInt32.toNat`, or the header's
`lean_usize_to_nat` for `USize.toNat` and its alias `USize.toBitVec` (`linked`) and a generated
callee whose declaration is no modeled extern (`undeclared`), a body of `callee` certified for the
module `[callee.declaration]` over the top-half primitives with the partial applications at its
arity and the call table over the lookup of `links` (`ready`) refines in the model of its closed
calls: `ShapedCallRefines` of `callee.lowered.function`, since those calls refine over the links
(`Header.closedCallsRefine_externLinks`).
-/
theorem linkedCallRefines
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (undeclared : callee.declaration.name ∉ Source.primNames)
    (ready :
      ShapedBodyReady certified program runtime projectionIds [callee.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [callee.declaration]))
        (fun name => links.lookup name) callee shapes callee.code) :
    ShapedCallRefines program runtime projectionIds Source.Model.prims shapes
      callee.lowered.function callee.declaration callee.code := by
  have refined := Header.closedCallsRefine_externLinks certified program checkedProgramInput
    header runtime projectionIds linked undeclared
  have entries := CallsRefineWith.entries_of_unmapped
    (EndToEnd.Closing.Input.Header.lookup_eq_none_of_externLinks linked fun _ member =>
      List.mem_singleton.1 member ▸ undeclared) refined
  intro arguments state entryState bodyState result typedArguments shaped bound execution
  refine ClightCallRun.of_heapBelowNext fun below => ?_
  exact clightCallRun callee checkedProgramInput baseContext_eq ready
    (R := (Source.Model.prims.closeCalls [callee.declaration]).call) (fun _ _ _ _ _ call => call)
    refined entries shaped below bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typedArguments
      (SourceStateTyped.enter _ _) bound)
    execution

end ShapedBodyReady

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap (ShapeContext)

namespace Closing

namespace Input

/--
**The closing theorem of a body with object `cases` and calls of header-table functions (claim
compiler IR → C refinement).** `shapedCallRefines_of_validateShaped` with the call table `table` over the lookup of a
list `links` of names and functions linked to the table bodies of their names or of their narrow
conversions, or to the header's `lean_usize_to_nat` for `USize.toNat` and its alias `USize.toBitVec`
(`linked`, `Header.ExternLink`), for a declaration that is not an extern of the source model
(`notExtern`): every witness that passes `BodyModule.validateShaped` for the profile
`BodyProfile.header`, the call table `table`, the object-tag layer `ObjectTagLayer.header`, the
module `[input.declaration]` and no shaped calls (`checked`) gives `ShapedCallRefines` of the
input's Clight function, by `ShapedBodyReady.linkedCallRefines`.
-/
theorem shapedCallRefines_of_validateShaped_linked (input : Input)
    (inline : input.inlineClosure = true) {shapes : ShapeContext}
    (notExtern : input.declaration.name ∉ Source.primNames)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (table : BodyModule (input.headerProgram inline) (fun name => links.lookup name))
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : callee.declaration = input.declaration)
    (code_eq : callee.code = input.code)
    (lowered_eq : callee.lowered = input.lowered)
    {witness : ShapedWitness}
    (checked :
      BodyModule.validateShaped
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls [input.declaration]))
          table
          (some (ObjectTagLayer.header input.programCertificate []
            (input.inlineHeader_build_eq inline) (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          shapes [input.declaration] none callee witness input.code = true) :
    ShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes
      input.function input.declaration input.code := by
  have ready := BodyModule.validateShaped_sound (certified := input.programCertificate)
    witness input.code checked
  rw [← declaration_eq, ← code_eq] at ready
  have undeclared : callee.declaration.name ∉ Source.primNames := by
    rw [declaration_eq]
    exact notExtern
  obtain ⟨header⟩ := input.headerCertificates.2
  have claim :=
    ShapedBodyReady.linkedCallRefines callee rfl header baseContext_eq linked undeclared ready
  rw [declaration_eq, code_eq, lowered_eq] at claim
  exact claim

end Input

end Closing

end CertiLean.EndToEnd

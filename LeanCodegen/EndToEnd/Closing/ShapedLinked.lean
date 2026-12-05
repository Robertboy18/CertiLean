/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Closing.Shaped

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
`cases` may call header-table externs (`ShapedBodyReady.externCall`).

`Closing.Input.shapedCallRefines_of_validateShaped_linked` states it for every generated callee
with the base context, declaration, body and lowering of an input, from one kernel evaluation of
`BodyModule.validateShaped` with a call table over the lookup of `links`; `certify_codegen` applies
it at the generated callee of an input of the callee route or of the line route
(`Tactic.Codegen.Shaped`).

The claim is `ShapedCallRefines` (claim level 1), as for the empty call table.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.Simulation.Concrete.Heap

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
**The claim of a body with object `cases` and calls of header-table functions (claim level 1).**
For the literal header `header` of the certificate, a list `links` of names and Clight functions
in which each function is the function of the table body of its name over an injective naming, the
table body of a narrow conversion `UInt8.toNat`, `UInt16.toNat` or `UInt32.toNat`, or the header's
`lean_usize_to_nat` for `USize.toNat` and its alias `USize.toBitVec` (`linked`) and a generated
callee whose declaration is no modeled extern (`undeclared`), a body of `callee` certified for the
module `[callee.declaration]` over the top-half primitives with the partial applications at its
arity and the call table over the lookup of `links` (`ready`) refines in the model of its closed
calls: `ShapedCallRefines` of `callee.lowered.function`. A closed call of a linked name is an extern
step (`Source.closedCall_cases`), which refines by `Header.callsRefine_externLinks`; a closed call
of the declaration's own name maps no function, since a linked name is a modeled extern
(`Header.ExternLink.mem_primNames`).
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
  have undeclaredAll : ∀ d ∈ [callee.declaration], d.name ∉ Source.primNames := by
    intro d member
    rw [List.mem_singleton] at member
    subst member
    exact undeclared
  have refined :
      CallsRefine program runtime projectionIds [callee.declaration]
        (fun name => links.lookup name)
        (Source.Model.prims.closeCalls [callee.declaration]).call := by
    intro name arguments state finalState result call function mapped
    rcases Source.closedCall_cases call.2 with primitive | ⟨d, member, rfl, -⟩
    · exact Header.callsRefine_externLinks certified program checkedProgramInput header runtime
        projectionIds linked undeclaredAll name arguments state finalState result
        ⟨call.1, primitive⟩ function mapped
    · rw [List.mem_singleton] at member
      subst member
      obtain ⟨before, after, rfl, -⟩ := List.lookup_eq_some_iff.1 mapped
      exact absurd (Header.ExternLink.mem_primNames
        (linked (_, function) (List.mem_append_right before List.mem_cons_self))) undeclared
  intro arguments state entryState bodyState result typedArguments shaped below bound execution
  exact clightCallRun callee checkedProgramInput baseContext_eq ready
    (R := (Source.Model.prims.closeCalls [callee.declaration]).call) (fun _ _ _ _ _ call => call)
    refined shaped below bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typedArguments
      (SourceStateTyped.enter _ _) bound)
    execution

end ShapedBodyReady

end LeanCodegen.CompCert.V318.Concrete.Runtime

namespace LeanCodegen.EndToEnd

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
open LeanCodegen.Simulation.Concrete.Heap (ShapeContext)

namespace Closing

namespace Input

/--
**The closing theorem of a body with object `cases` and calls of header-table functions (claim
level 1).** `shapedCallRefines_of_validateShaped` with the call table `table` over the lookup of a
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

end LeanCodegen.EndToEnd

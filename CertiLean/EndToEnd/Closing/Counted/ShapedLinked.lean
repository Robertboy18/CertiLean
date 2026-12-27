/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Shaped
public import CertiLean.EndToEnd.Closing.Shaped.Linked
public import CertiLean.Simulation.Concrete.Heap.Header.Calls

/-!
# The closing theorem for a counted self tail body that calls header-table functions

A counted body with object `cases` and self tail calls (`Closing/Counted/Shaped.lean`) may call the
functions of `lean.h` with a header row, or the narrow conversions, that the lowered file defines,
as a body of the shaped route does (`Closing/Shaped/Linked.lean`), for example a comparison
`x == y` of two `UInt32`s (`UInt32.decEq`) whose result a `cases` then reads:

* `Header.countedCallsRefine_closedExternLinks`: for every module `P` that declares no modeled
  extern and a list `links` of header-row and conversion links (`Header.ExternLink`), every call
  relation of calls closed over `P` is `CountedCallsRefine` over the lookup of `links` at every
  headroom: a closed call is a modeled extern step, a counted run of its linked function
  (`Header.countedCallsRefine_externLinks`), or a run of the body of a declaration of `P`, whose
  name the lookup does not map (`Header.ExternLink.mem_primNames`).
* `Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails_linked`: the closing
  theorem `Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails` with the call
  table over the lookup of `links`, by `SelfTailCallee.countedShapedCallRefinesWith`.

Both hold for every program; the claim is `CountedShapedCallRefines` (compiler IR → C refinement).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/--
**The closed calls of a module are counted runs over a list of header-row and conversion links.**
For the program `program` of a certificate `certified` (`checkedProgramInput`) and its literal
header `header`, a list `links` of names and Clight functions with `Header.ExternLink` of each
(`linked`), a module `P` of which no declaration is a modeled extern (`undeclared`) and a call
relation `R` whose calls are closed over `P` in the model of the top-half primitives with the
partial applications at the arities `globals` (`closed`), `R` is `CountedCallsRefine` at every
`headroom` over the lookup of `links`: a closed call is a modeled extern step
(`Source.closedCall_cases`), a counted run of the function of its link
(`Header.countedCallsRefine_externLinks`), or a run of the body of a declaration of `P`, whose
name maps no function, since a linked name is a modeled extern (`Header.ExternLink.mem_primNames`).
It holds for every module.
-/
theorem Header.countedCallsRefine_closedExternLinks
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
    {P : List (Decl .impure)} {links : List (Name × Clight.Function)} {headroom : Nat}
    {globals : GlobalInfo}
    {R : Source.CallRel (CertiLean.Runtime.model (Source.Model.prims.withPartialApply globals))}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (undeclared : ∀ d ∈ P, d.name ∉ Source.primNames)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall
          (rt := CertiLean.Runtime.model (Source.Model.prims.withPartialApply globals)) P
          (Source.Model.prims.withPartialApply globals).call Source.Model.enter
          Source.Model.leave name arguments state finalState result) :
    CountedCallsRefine program runtime projectionIds P (fun name => links.lookup name) headroom
      R := by
  intro name arguments state finalState result typedCall function mapped
  rcases Source.closedCall_cases (closed _ _ _ _ _ typedCall.2) with step | ⟨d, member, rfl, -⟩
  · exact Header.countedCallsRefine_externLinks certified program checkedProgramInput header
      runtime projectionIds (functions := fun _ => none)
      (calls := fun name arguments state finalState result =>
        Source.Model.Prim name arguments state finalState result)
      linked undeclared (fun _ _ _ _ _ call => call) (fun _ _ _ _ _ _ => rfl)
      name arguments state finalState result ⟨typedCall.1, step⟩ function mapped
  · exact nomatch
      (CertiLean.EndToEnd.Closing.Input.Header.lookup_eq_none_of_externLinks linked undeclared d
        member).symm.trans mapped

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap (ShapeSignature checkModule checkModule_sound)

namespace Closing

namespace Input

/--
**The closing theorem of a counted body with object `cases`, increments, self tail calls and calls
of header-table functions (compiler IR → C refinement).**
`countedShapedCallRefines_of_validateCountedShapedTails` with the call table `table` over the
lookup of a list `links` of names and functions linked to the table bodies of their names or of
their narrow conversions (`linked`, `Header.ExternLink`), for a declaration that is not an extern
of the source model (`notExtern`): for a self tail recursive callee `f` whose witness passes
`BodyModule.validateCountedShapedWith true` with the leaf check `setsGuarded true [] []` for the
profile `BodyProfile.header`, the call table `table`, the object-tag layer `ObjectTagLayer.header`
and the parameter shapes of the declaration under `signature`, in a module that passes `checkModule`
and claims no result shape for the modeled externs (`primResults`), the Clight function of the input
refines its body in the model of the closed calls of the declaration from every caller memory with
`CountsReady 0` (`CountedShapedCallRefines`), since those calls are counted runs over the links
(`Header.countedCallsRefine_closedExternLinks`, `SelfTailCallee.countedShapedCallRefinesWith`).
-/
theorem countedShapedCallRefines_of_validateCountedShapedTails_linked (input : Input)
    (inline : input.inlineClosure = true) {signature : ShapeSignature}
    (notExtern : input.declaration.name ∉ Source.primNames)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (table : BodyModule (input.headerProgram inline) (fun name => links.lookup name))
    (f : SelfTailCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : f.callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : f.callee.declaration = input.declaration)
    (code_eq : f.callee.code = input.code)
    (lowered_eq : f.callee.lowered = input.lowered)
    (moduleChecked : checkModule [input.declaration] signature = true)
    (primResults : ∀ name ∈ Source.primNames, signature.result name = none)
    {witness : ShapedWitness}
    (checked :
      BodyModule.validateCountedShapedWith true
          (fun c => CertiLean.Runtime.setsGuarded true [] [] c)
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls [input.declaration]))
          table
          (some (ObjectTagLayer.header input.programCertificate []
            (input.inlineHeader_build_eq inline) (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          (signature.locals input.declaration.name) [input.declaration] f.callee witness
          input.code = true) :
    CountedShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims
      (signature.locals input.declaration.name) input.function input.declaration input.code := by
  obtain ⟨header⟩ := input.headerCertificates.2
  rw [← declaration_eq] at moduleChecked notExtern
  rw [← declaration_eq, ← code_eq] at checked ⊢
  rw [show input.function = f.callee.lowered.function by rw [lowered_eq]; rfl]
  exact SelfTailCallee.countedShapedCallRefinesWith f rfl baseContext_eq
    (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
    (CertiLean.Simulation.Concrete.Heap.CallsShaped.prim primResults)
    (fun _ _ _ _ primitive => f.notPrimitive (Source.Model.Prim.mem_primNames primitive))
    (checkModule_sound moduleChecked)
    (fun _ closed =>
      Header.countedCallsRefine_closedExternLinks input.programCertificate
        (input.headerProgram inline) rfl header (input.headerRuntime inline)
        Program.GeneratedMainInlineHeader.identifiers.projection linked
        (fun _ member => List.mem_singleton.1 member ▸ notExtern) closed)
    (Header.lookup_eq_none_of_externLinks linked
      (fun _ member => List.mem_singleton.1 member ▸ notExtern) _ (List.mem_singleton.2 rfl))
    (BodyModule.validateCountedShapedWith_sound (certified := input.programCertificate) witness
      f.callee.code checked)
    (Source.Model.prims_keepsCounted.withPartialApply _) fun _ guarded => guarded

end Input

end Closing

end CertiLean.EndToEnd

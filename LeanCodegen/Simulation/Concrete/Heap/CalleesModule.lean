/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Heap.CallRun

/-!
# Call-free counted callees as a counted module

`CountedCallees.countedModule`: the counted callees `callees` of a module (`CountedCallees`) are
a counted module (`CountedModule`) at the signatures of the callees (`CountedCallee.toSignature`,
`Heap/CallRun.lean`): each call-free body is a counted run with calls
(`CountedCallRunReady.ofCountedRunReady`). The results on `CountedModule`
(`Heap/ModuleBoundary.lean`) therefore hold of `CountedCallees` at these signatures.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
open LeanCodegen.Simulation.Concrete.Heap

/--
**Counted callees are a counted module.** The counted callees `callees` of the module `P` over
`primitives` (`CountedCallees`) are a counted module (`CountedModule`) at the signatures of the
callees (`CountedCallee.toSignature`): the program is the one of the certificate, the declarations
named by a signature are its callee's, no primitive call answers the name of a signature, and every
call-free body is a counted run with calls at every headroom
(`CountedCallRunReady.ofCountedRunReady`).
-/
theorem CountedCallees.countedModule
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {P : List (Decl .impure)}
    {callees : Name → Option (CountedCallee certified program runtime projectionIds primitives)}
    (counted : CountedCallees P callees) :
    CountedModule projectionIds primitives P
      (fun name => (callees name).map CountedCallee.toSignature) where
  input_eq := counted.input_eq
  declaration_eq name signature signature_eq d member named := by
    change (callees name).map CountedCallee.toSignature = some signature at signature_eq
    obtain ⟨callee, found, rfl⟩ := Option.map_eq_some_iff.1 signature_eq
    exact counted.declaration_eq name callee found d member named
  primitive name arguments state finalState result call := by
    change (callees name).map CountedCallee.toSignature = none
    exact Option.map_eq_none_iff.2 (counted.primitive name arguments state finalState result call)
  ready name signature signature_eq headroom := by
    change (callees name).map CountedCallee.toSignature = some signature at signature_eq
    obtain ⟨callee, -, rfl⟩ := Option.map_eq_some_iff.1 signature_eq
    exact .ofCountedRunReady (callee.ready headroom)

end LeanCodegen.CompCert.V318.Concrete.Runtime

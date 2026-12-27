/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Laws
public import CertiLean.Simulation.Call.Closure

/-!
# The partial-application helpers in the concrete Clight model

A partial application `let x := pap f ys` is emitted as a call of
`lean_alloc_closure` followed by one call of `lean_closure_set` per fixed
argument, and a closure application `let x := f ys` with at most 16 arguments
as a call of `lean_apply_N`. This module supplies the call targets of these
helpers for the
concrete pre-`SimplLocals` Clight model `Concrete.clightModel`:

* `Clight1.RuntimeHeader.partialApplicationCertificate_of_build`: the
  source-stage header reconstructed by `Clight1.RuntimeHeader.build` (the header
  of every complete-program certificate of the recorded examples) declares
  `lean_alloc_closure` and `lean_closure_set` exactly as the ordinary runtime
  specification does;
* `Clight1.RuntimeHeader.closureApplicationCertificate_of_build`: that header
  declares `lean_apply_N` for every arity `N` of the fixed-application table;
* `allocationTarget_of_function_entry`, `setterTarget_of_function_entry` and
  `applicationTarget_of_function_entry`:
  in `Concrete.clightModel program runtime`, for a checked program whose input
  is the assembled complete program, at every memory state and in the local
  environment of any function entry whose parameters and variables do not
  declare the helper's identifier, a call of the helper's identifier resolves
  to the header's external declaration.

The global-environment and function-classification laws are the concrete ones
of `Concrete.Laws`, so no hypothesis record remains. These are the call-target
ingredients of a `pap` let step and of a closure application; the execution of
the externals (a runtime layer for them) and a heap relation for closure objects
are not modelled yet.
-/

@[expose] public section

namespace CertiLean.EmitC.Clight1.RuntimeHeader

open CertiLean.CompCert.V318

/--
The source-stage header reconstructed by `build` declares the closure allocator
`lean_alloc_closure` and the fixed-argument setter `lean_closure_set` of the
ordinary runtime specification.
-/
theorem partialApplicationCertificate_of_build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (built : build context importedInitializationFunctions = .ok header) :
    Nonempty
      (PartialApplicationHeaderClight.HeaderBoundaryCertificate context header) := by
  obtain ⟨allocation⟩ :=
    externalBoundaryCertificate_of_build context importedInitializationFunctions
      header _ (PartialApplicationHeaderClight.allocationSpec_mem_externalSpecs context)
      built
  obtain ⟨setter⟩ :=
    externalBoundaryCertificate_of_build context importedInitializationFunctions
      header _ (PartialApplicationHeaderClight.setterSpec_mem_externalSpecs context)
      built
  exact ⟨{ allocation, setter }⟩

/--
The source-stage header reconstructed by `build` declares the closure
application `lean_apply_N` of every arity `N` of the fixed-application table
exactly as the ordinary runtime specification does.
-/
theorem closureApplicationCertificate_of_build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (arity : ClosureApplicationHeaderClight.FixedArity)
    (built : build context importedInitializationFunctions = .ok header) :
    Nonempty
      (ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate context header
        arity) :=
  externalBoundaryCertificate_of_build context importedInitializationFunctions
    header _ (ClosureApplicationHeaderClight.fixedSpec_mem_externalSpecs context arity)
    built

end CertiLean.EmitC.Clight1.RuntimeHeader

namespace CertiLean.CompCert.V318.Concrete.Closure

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

variable
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {boundary : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}

/--
In the concrete Clight model of `program`, whose input is the assembled program
of `certified`, a call of `lean_alloc_closure` from the entry of `function`
resolves to the header's external closure allocator at every memory state,
provided `function`'s parameters and variables do not declare its identifier.
-/
def allocationTarget_of_function_entry
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved boundary clightContext runtimeHeader main)
    (program : CheckedProgram)
    (input : program.input = certified.program)
    (runtime : Runtime.Interface)
    (header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : (clightModel program runtime).Memory}
    (allocation :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        function locals)
    (identifierAbsent :
      header.allocationIdentifier ∉
        (function.parameters ++ function.variables).map Prod.fst) :
    PartialApplicationAllocationExecution.ResolvedTarget
      (clightModel program runtime) locals temps memory clightContext header :=
  PartialApplicationAllocationExecution.resolvedTarget certified
    header (input ▸ Laws.globalEnvironment program runtime memory)
    (Laws.functionClassification program runtime) (allocation.elim (·.localAbsent identifierAbsent))

/--
In the concrete Clight model of `program`, whose input is the assembled program
of `certified`, a call of `lean_closure_set` from the entry of `function`
resolves to the header's external closure setter at every memory state,
provided `function`'s parameters and variables do not declare its identifier.
-/
def setterTarget_of_function_entry
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved boundary clightContext runtimeHeader main)
    (program : CheckedProgram)
    (input : program.input = certified.program)
    (runtime : Runtime.Interface)
    (header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : (clightModel program runtime).Memory}
    (allocation :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        function locals)
    (identifierAbsent :
      header.setterIdentifier ∉
        (function.parameters ++ function.variables).map Prod.fst) :
    PartialApplicationSetterExecution.ResolvedTarget
      (clightModel program runtime) locals temps memory clightContext header :=
  PartialApplicationSetterExecution.resolvedTarget certified
    header (input ▸ Laws.globalEnvironment program runtime memory)
    (Laws.functionClassification program runtime) (allocation.elim (·.localAbsent identifierAbsent))

/--
In the concrete Clight model of `program`, whose input is the assembled program
of `certified`, a call of `lean_apply_N` (`N = arity.value`) from the entry of
`function` resolves to the header's external closure application at every
memory state, provided `function`'s parameters and variables do not declare its
identifier.
-/
def applicationTarget_of_function_entry
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved boundary clightContext runtimeHeader main)
    (program : CheckedProgram)
    (input : program.input = certified.program)
    (runtime : Runtime.Interface)
    (arity : ClosureApplicationHeaderClight.FixedArity)
    (header :
      ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate
        clightContext runtimeHeader arity)
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : (clightModel program runtime).Memory}
    (allocation :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        function locals)
    (identifierAbsent :
      header.identifier ∉
        (function.parameters ++ function.variables).map Prod.fst) :
    ClosureApplicationExecution.FixedResolvedTarget
      (clightModel program runtime) locals temps memory clightContext arity header :=
  ClosureApplicationExecution.fixedResolvedTarget certified arity
    header (input ▸ Laws.globalEnvironment program runtime memory)
    (Laws.functionClassification program runtime) (allocation.elim (·.localAbsent identifierAbsent))

end CertiLean.CompCert.V318.Concrete.Closure

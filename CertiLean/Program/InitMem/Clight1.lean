/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.InitMem

/-!
# Initial memory under the Clight1 runtime header

`Program.InitMem` constructs the initial memory of a complete-program certificate whose header is
built by `GeneratedMain.InlineRuntimeHeaderClight.build`. This module does the same for the
header of `Clight1.RuntimeHeader.build`, the header stage of `EndToEnd.Config.lp64`:

* `Clight1.RuntimeHeader.build_initializersReady`: every header that `build` produces is
  initializer-ready, as all of its definitions are functions;
* `Program.Certificate.lp64Clight1_initialMemory_exists`: an LP64 complete-program certificate
  with that header has an initial memory.
-/

@[expose] public section

namespace CertiLean.EmitC.Clight1.RuntimeHeader

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Global
open CertiLean.EmitC

/--
Every header that `build` produces is initializer-ready in every global environment: all of its
definitions are functions.
-/
theorem build_initializersReady
    (environment : Environment)
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (built :
      build context importedInitializationFunctions = .ok header) :
    HeaderInitializersReady environment header := by
  lowering_cases built [build]
    with onceCellIds initializationIds literalIds externalDefinitions
  subst built
  unfold HeaderInitializersReady
  refine
    definitionsInitializersReady_append environment ?_
      (runtimeHeaderLowerExternals_initializersReady
        environment context hexternalDefinitions)
  apply definitionsInitializersReady_of_functions
  intro entry member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, rfl⟩

end CertiLean.EmitC.Clight1.RuntimeHeader

namespace CertiLean.EmitC.Program

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Global
open CertiLean.EmitC

/--
An LP64 complete-program certificate whose header is built by `Clight1.RuntimeHeader.build` has a
concrete initial memory, with no remaining static initialization premise.
-/
theorem Certificate.lp64Clight1_initialMemory_exists
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output
        resolved runtime LP64ClightContext.context header main)
    (importedInitializationFunctions : List String)
    (headerBuilt :
      Clight1.RuntimeHeader.build
          LP64ClightContext.context importedInitializationFunctions =
        .ok header) :
    ∃ memory,
      initialMemory certificate.unit = some memory :=
  initialMemory_exists certificate.unit <|
    assemble_initialMemoryReady_of_context
      LP64ClightContext.context header certificate.surfaceUnit certificate.clight.lowered
        certificate.strings main certificate.unit
        (by
          simpa [Program.Certificate.surfaceUnit] using
            certificate.clight.lower_eq)
        (Clight1.RuntimeHeader.build_initializersReady
          (ofProgram certificate.unit) LP64ClightContext.context
          importedInitializationFunctions header headerBuilt)
        lp64ClightContext_initializersAligned certificate.assemble_eq

end CertiLean.EmitC.Program

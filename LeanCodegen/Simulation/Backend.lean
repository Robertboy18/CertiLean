/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.CompCert.V318.Backend
import LeanCodegen.Simulation.Main.Adapter

/-!
# Termination of the adapted program at Clight

`ClightTraceAlgebra.ofSubsingleton` is the trace algebra of a Clight model
with at most one trace, and `adaptedProgramClightTerminates` turns the
standard whole-program execution of the adapted process entry into
`Terminates` of the checked-Clight semantics. The step to CompCert's assembly
is the Rocq theorem `leancodegen_asm_terminates` of the run file that
`lake exe certify --compcert` exports.
-/

namespace LeanCodegen.CompCert.V318.BackendBridge

/--
The trace algebra of a Clight model with at most one trace: the empty trace
of the model, which every concatenation returns. The concrete model of a
runtime that records no observable event has it (the traces of
`EndToEnd.dispatcher` are `Unit`).
-/
def ClightTraceAlgebra.ofSubsingleton (model : ClightSemantics.Model)
    [Subsingleton model.Trace] : ClightTraceAlgebra model where
  empty := model.emptyTrace
  append _ _ := model.emptyTrace
  empty_append _ := Subsingleton.elim _ _
  append_empty _ := Subsingleton.elim _ _
  append_assoc _ _ _ := rfl
  empty_eq := rfl

end LeanCodegen.CompCert.V318.BackendBridge

/-!
## Clight termination of the adapted process entry
-/

namespace LeanCodegen.EmitC.BackendComposition

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.BackendBridge
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMainSimulation

/--
The exact adapted generated program has a terminating checked-Clight behavior.
The retained trace is the concatenation of the per-transition traces from the
already proved standard whole-program execution.
-/
theorem adaptedProgramClightTerminates
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {adapter : EntryAdapter.Certificate executable}
    {generatedMain : GeneratedMain.Certificate adapter.occurrence}
    {data : InitializationPrefixLoweringData generatedMain}
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (resources :
      AdaptedProgramExecutionResources adapter generatedMain data model
        allocator initialMemory)
    (traceAlgebra : ClightTraceAlgebra model) :
    ∃ trace,
      Terminates traceAlgebra.toTraceAlgebra
        (clightSemantics model
          (ClightSemantics.functionEntry1 model allocator)
          adapter.program)
        trace resources.resultBits := by
  obtain ⟨initialState, finalState, traces, initial, execution, final⟩ :=
    resources.standardWholeProgramExecution
  exact
    ⟨traceAlgebra.toTraceAlgebra.concat traces,
      Terminates.ofClightSteps traceAlgebra.toTraceAlgebra
        initial execution final⟩

end LeanCodegen.EmitC.BackendComposition

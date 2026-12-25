/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.Counted.ExternalUnion
import CertiLeanTest.Heap.CallRun

/-!
# Counted call runs at the closure-application runtime

* An example: `Steps.ofRuntimeExtension` moves every Clight run over `runtime` to
  `externalUnion runtime added`, for every program, runtime and set of added rules.
* `firstExport_closureApplicationCallRun`: the counted call of the generated function of
  `firstExport` over `dispatcher checked` (`firstExport_callRun`) is one over the
  closure-application runtime `ClosureApplicationRuntimeLayer.extend checked (dispatcher checked)`
  (`ClightCallRunBetween.externalUnion`).
* An example: for every program, the counted call refinement of a module over `dispatcher program`
  is one over `ClosureApplicationRuntimeLayer.extend program (dispatcher program)`
  (`CountedCallsRefine.closureApplication`).
-/

namespace CertiLeanTest.Heap.ClosureApplicationCallRun

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd.FirstExport
open CertiLeanTest.Heap.Run CertiLeanTest.Heap.CallRun

/-- Every Clight run over `runtime` is one over `externalUnion runtime added`. -/
example {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {added :
      Clight.ExternalFunction → List Value → Memory.State → runtime.Trace → Value →
        Memory.State → Prop}
    {source target : ClightSemantics.State (clightModel program runtime)}
    {traces : List runtime.Trace}
    (steps :
      ClightSemantics.Steps (clightModel program runtime)
        (Laws.Clight1FunctionEntry program runtime) source traces target) :
    ClightSemantics.Steps (clightModel program (externalUnion runtime added))
      (Laws.Clight1FunctionEntry program (externalUnion runtime added))
      (source.withGlobals
        (clightGlobals program runtime program.input (externalUnion runtime added).externalCall))
      traces
      (target.withGlobals
        (clightGlobals program runtime program.input (externalUnion runtime added).externalCall)) :=
  Steps.ofRuntimeExtension (base := runtime)
    (externalCall := (externalUnion runtime added).externalCall) Or.inl steps

/-- **A counted call at the closure-application runtime (compiler IR → C refinement).** The counted call of the
generated function of `firstExport` on the pair from `callerState`, from headroom 15 to 14, over
`ClosureApplicationRuntimeLayer.extend checked (dispatcher checked)`. -/
theorem firstExport_closureApplicationCallRun (primitives : CertiLean.Runtime.Primitives) :
    CountedClightCallRun checked
      (ClosureApplicationRuntimeLayer.extend checked (CertiLean.EndToEnd.dispatcher checked))
      Program.GeneratedMainInlineHeader.identifiers.projection
      (firstExportCallee (CertiLean.EndToEnd.dispatcher checked)).lowered.function
      (GeneratedValueType ·
        (firstExportCallee (CertiLean.EndToEnd.dispatcher checked)).declaration.type)
      15 14 [.heap 1] callerState (CertiLean.Source.Model.leave callerState releasedState)
      (.heap 0) :=
  (firstExport_callRun primitives).externalUnion _

/-- The counted call refinement of a module over `dispatcher program` is one over the
closure-application runtime over it. -/
example {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function} {headroom : Nat}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines :
      CountedCallsRefine program (CertiLean.EndToEnd.dispatcher program) projectionIds P
        functions headroom calls) :
    CountedCallsRefine program
      (ClosureApplicationRuntimeLayer.extend program (CertiLean.EndToEnd.dispatcher program))
      projectionIds P functions headroom calls :=
  refines.closureApplication

end CertiLeanTest.Heap.ClosureApplicationCallRun

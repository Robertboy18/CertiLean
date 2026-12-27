/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Import
public import CertiLean.Simulation.Concrete.Call.ImportCheck

/-!
# The calls of a caller module into a certified callee module

In the C file of a caller module, a function of another module is an `EF_external` declaration,
so the caller's generated code calls it through the runtime. This file gives the runtime and the
contract of those calls.

* `ImportRuntimeLayer.interface callee importsOf`: the interface whose external calls are the
  import calls of the checked program `callee` over its dispatcher (`ImportRuntimeLayer.Call
  callee (dispatcher callee) importsOf`): an external call at an external function to which
  `importsOf` assigns an internal function of `callee` runs that function in `callee`. The
  caller's runtime is the generated runtime over it, `GeneratedRuntime (interface callee
  importsOf) program dispatcherIds`: the data and closure layers of the caller's own program over
  the import calls.
* `GeneratedRuntime.externalCall_of_base`: every call of `base` is a call of the generated runtime
  over `base`.
* `ImportRuntimeLayer.Call.assigned`: an import call is at an external function to which the
  import map assigns a function.
* `ImportRuntimeLayer.not_externalCall_interface`: the import interface answers no call of an
  external function to which the import map assigns no function.
* `ImportRuntimeLayer.excludesOn_interface`: when `importsOf` assigns no function to a payload of
  the generated runtime (the `lean_*` functions whose calls are functional), the interface has no
  transition for a payload (`GeneratedRuntime.ExcludesOn`), the premise of the scope "every `base`
  with `GeneratedRuntime.ExcludesOn base`" of `certilean`.
* `importCallsRefine_of_callsRefine`: **the callee's certificate is the contract of the caller's
  import calls.** When the typed calls of `calls` refine over the functions `functions` of
  `callee` at its dispatcher (`CallsRefine callee (dispatcher callee) dispatcherIds P functions
  calls`, which `callsRefine_importModule` and `CalleeEntryReady.callsRefine_importModule` give
  from the callee's certificates for the calls of `Source.Model.prims.importModule`), and each
  external function that `externals` maps a name to is assigned by `importsOf` the function that
  `functions` maps that name to, at its parameter types, then the import calls refine
  (`ImportCallsRefine`) in every checked program over the generated runtime over
  `interface callee importsOf`. The callee's certificate discharges the premise; there is no
  assumed one.

Proof scope: (1) for the calls, from the callee's certificate; these are statements for every
callee, caller program and import map, not one example.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- Every call of `base` is a call of the generated runtime over `base`: the six layers of the
generated runtime add calls to their base (`externalUnion`). -/
theorem GeneratedRuntime.externalCall_of_base {base : Runtime.Interface}
    {program : CheckedProgram} {ids : ProjectionHeaderClight.Identifiers}
    {external : Clight.ExternalFunction} {arguments : List Value} {memory : Memory.State}
    {trace : base.Trace} {result : Value} {finalMemory : Memory.State}
    (call : base.externalCall external arguments memory trace result finalMemory) :
    (GeneratedRuntime base program ids).externalCall external arguments memory trace result
      finalMemory :=
  .inl (.inl (.inl (.inl (.inl (.inl call)))))

namespace ImportRuntimeLayer

/-- The interface whose external calls are the import calls of the checked program `callee`
over its dispatcher: an external call at an external function to which `importsOf` assigns an
internal function of `callee` runs that function in `callee` over `EndToEnd.dispatcher callee`
and records no event (`Call`). Its trace type is that of the dispatcher, `Unit`. -/
def interface (callee : CheckedProgram)
    (importsOf : Clight.ExternalFunction → Option Clight.Function) : Runtime.Interface where
  Trace := (EndToEnd.dispatcher callee).Trace
  emptyTrace := (EndToEnd.dispatcher callee).emptyTrace
  externalCall := Call callee (EndToEnd.dispatcher callee) importsOf

/-- An import call is at an external function to which `importsOf` assigns a function. -/
theorem Call.assigned {callee : CheckedProgram} {base : Runtime.Interface}
    {importsOf : Clight.ExternalFunction → Option Clight.Function}
    {external : Clight.ExternalFunction} {arguments : List Value} {memory : Memory.State}
    {trace : base.Trace} {result : Value} {finalMemory : Memory.State}
    (call : Call callee base importsOf external arguments memory trace result finalMemory) :
    ∃ definition, importsOf external = some definition := by
  cases call with
  | run assigned _ _ => exact ⟨_, assigned⟩

/-- The import interface answers no call of an external function to which `importsOf` assigns no
function. -/
theorem not_externalCall_interface {callee : CheckedProgram}
    {importsOf : Clight.ExternalFunction → Option Clight.Function}
    {external : Clight.ExternalFunction} (unassigned : importsOf external = none)
    {arguments : List Value} {memory finalMemory : Memory.State}
    {trace : (interface callee importsOf).Trace} {result : Value} :
    ¬ (interface callee importsOf).externalCall external arguments memory trace result
      finalMemory := fun call => by
  obtain ⟨_, assigned⟩ := Call.assigned call
  rw [unassigned] at assigned
  cases assigned

/-- When `importsOf` assigns no function to a payload of the generated runtime, the import
interface has no transition for a payload. -/
theorem excludesOn_interface {callee : CheckedProgram}
    {importsOf : Clight.ExternalFunction → Option Clight.Function}
    (unassigned : ∀ external, GeneratedRuntime.Payload external → importsOf external = none) :
    GeneratedRuntime.ExcludesOn (interface callee importsOf) where
  excluded payload call := by
    obtain ⟨_, assigned⟩ := Call.assigned call
    rw [unassigned _ payload] at assigned
    cases assigned

end ImportRuntimeLayer

/--
**The callee's certificate is the contract of the caller's import calls (compiler IR → C refinement).**

Let the typed calls of `calls` for `P` refine over the function map `functions` of the checked
program `callee` at its dispatcher (`CallsRefine callee (EndToEnd.dispatcher callee)
EndToEnd.dispatcherIds P functions calls`; `EndToEnd.callsRefine_importModule` gives it from the
certificates of the callee module for `calls := (Source.Model.prims.importModule P').call`), and
let `importsOf` assign each external function that `externals` maps a name to the function that
`functions` maps that name to, whose parameter types are the ones `externals` lists (`imported`).
Then, in every checked program `program`, the typed calls of `calls` of the names that
`externals` maps refine as external calls of the generated runtime over the import interface
`ImportRuntimeLayer.interface callee importsOf` (`ImportCallsRefine`): an import call runs the
callee's function in `callee` (`ImportRuntimeLayer.call_of_clightCallRun`; the argument casts move
across programs, `ArgumentsCasted.transfer`).
-/
theorem importCallsRefine_of_callsRefine {callee program : CheckedProgram}
    {importsOf : Clight.ExternalFunction → Option Clight.Function} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {externals : Name → Option (Clight.ExternalFunction × List Clight.CType)}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines :
      CallsRefine callee (EndToEnd.dispatcher callee) EndToEnd.dispatcherIds P functions calls)
    (imported : ∀ name external parameterTypes,
      externals name = some (external, parameterTypes) →
        ∃ function, functions name = some function ∧ importsOf external = some function ∧
          parameterTypes = function.parameters.map Prod.snd) :
    ImportCallsRefine program
      (GeneratedRuntime (ImportRuntimeLayer.interface callee importsOf) program
        EndToEnd.dispatcherIds)
      EndToEnd.dispatcherIds P externals calls := by
  intro name arguments state finalState result typedCall external parameterTypes mapped
  obtain ⟨function, functionMapped, assigned, rfl⟩ :=
    imported name external parameterTypes mapped
  obtain ⟨reads, run⟩ :=
    refines name arguments state finalState result typedCall function functionMapped
  refine ⟨reads, ?_⟩
  intro reserved allocation memory argumentValues related _ valid argumentsRelated casted
  obtain ⟨resultValue, finalMemory, finalAllocation, call, extension, frame, relation,
      valueRelated, resultTyped⟩ :=
    ImportRuntimeLayer.call_of_clightCallRun assigned (fun _ => rfl) run related valid
      argumentsRelated casted.transfer
  exact ⟨_, resultValue, finalMemory, finalAllocation,
    GeneratedRuntime.externalCall_of_base (base := ImportRuntimeLayer.interface callee importsOf)
      call,
    extension, frame, relation, trivial, valueRelated, resultTyped⟩

end CertiLean.CompCert.V318.Concrete.Runtime

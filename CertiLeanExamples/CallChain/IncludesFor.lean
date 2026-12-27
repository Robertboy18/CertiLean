/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all CertiLeanExamples.CallChain.Mid
import all CertiLeanExamples.IncludesFor
public import CertiLeanExamples.CallChain.Mid
public import CertiLeanExamples.IncludesFor
public import CertiLean.EndToEnd.Runtime.FieldEntryOn

/-!
# `top` at every runtime that meets the helper contracts at the external functions it calls

The C function of `top` calls the one of `mid`, which calls the one of `leaf`, which calls the
internal `lean_box` and two external functions of the generated runtime: `lean_alloc_ctor` and
`lean_ctor_set` (`CalledExternal`, the set computed from the four bodies by
`Source.Claim.calledExternals_eq_of_check`).
`GeneratedRuntime.IncludesOn CalledExternal runtime checked ids` says that `runtime` meets the
helper contracts of the generated runtime at these two external functions, and its other external
calls are free.

* `topReturnsField`: `EndToEnd.ReturnsFieldAtCalls` at `top`'s function, argument `x`, field `0` and
  word `x.toUInt32`, at every runtime with `IncludesOn CalledExternal`: `topReturns_some` at the
  generated runtime over it, moved to it (`EndToEnd.ReturnsFieldAtCalls.of_includesOn`, with the
  kernel check `Source.Claim.callsClosedCheck` at `functionIdentifiers`, and the external functions
  that the C functions of `top`, `mid`, `leaf` and `lean_box` call,
  `Source.Claim.CalledExternals checked functionIdentifiers`, are the two of `CalledExternal`:
  `Source.Claim.calledExternals_eq_of_check` at their list);
* `includesFor_restrict`: the generated runtime cut down to the two external functions meets
  `IncludesOn CalledExternal` (`GeneratedRuntime.includesOn_restrict`), an instance of the premise;
* `topEntry_runs`: the `int (void)` entry that calls `top` on `x` and returns field `0` of the
  object, `lean_unbox(lean_ctor_get(t, 0))` inline (`EntryPointClight.callFieldEntry`), appended to
  `checked` as its `main`, runs from every initial state to `x` at every runtime with
  `IncludesOn CalledExternal` (`EndToEnd.entryProgram_runs_field`), at every checked program with
  that input.

These are statements about the one program `checked` of `top`, `mid` and `leaf`, for every
runtime interface, identifier set, byte, memory and continuation (and, in `topEntry_runs`, every
entry identifier and temporary). `EndToEnd.WrapOf.wrapOfEntry_runs`
(CertiLeanExamples/WrapOf/IncludesFor.lean) is the same statement at `wrapOf`.
-/

@[expose] public section

namespace CertiLean.EndToEnd.CallChain

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.Source.Claim (CalledExternals calledExternals_eq_of_check)

noncomputable section

/-- The external functions that the call of `top`'s C function reaches: `lean_alloc_ctor` and
`lean_ctor_set`. -/
def CalledExternal (external : Clight.ExternalFunction) : Prop :=
  external = ConstructorAllocation.external LP64ClightContext.context ∨
    external = ObjectSet.setterExternal LP64ClightContext.context

/-- The CompCert identifier of `top`'s C function. -/
def topIdentifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier topFunction.definition.name

/-- The CompCert identifier of the internal `lean_box` that `leaf` calls. -/
def boxIdentifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier "lean_box"

/-- The checked program defines `topIdentifier` as the lowered function of `top`. -/
theorem lookup_topIdentifier :
    checked.input.definitions.lookup topIdentifier =
      some (.function (.internal topLowered.function)) := by
  kernel_rfl

/-- The parameter types of `top`'s C function: one `uint8_t`. -/
theorem topLowered_parameterTypes :
    topLowered.function.parameters.map Prod.snd = [ScalarClight.uint8Type] := by
  kernel_rfl

/-- The CompCert identifiers of the C functions of `top`, `mid`, `leaf` and `lean_box`. -/
def functionIdentifiers : List Clight.Ident :=
  [topIdentifier, midIdentifier, leafIdentifier, boxIdentifier]

/-- **The generated runtime cut down to `lean_alloc_ctor` and `lean_ctor_set` meets
`IncludesOn CalledExternal`** (`GeneratedRuntime.includesOn_restrict`): an instance of the premise
of `topReturnsField` and `topEntry_runs`, a runtime that has no external call at any other external
function. Every base and identifier set. -/
theorem includesFor_restrict (base : Concrete.Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) :
    GeneratedRuntime.IncludesOn CalledExternal
      (GeneratedRuntime.restrict CalledExternal base checked ids) checked ids :=
  GeneratedRuntime.includesOn_restrict CalledExternal base checked ids

/-- **The call of `top`'s generated C function returns an object whose field `0` holds
`lean_box(x)`, at every runtime with `IncludesOn CalledExternal`.** For every runtime interface
`runtime`, identifier set `ids` with `IncludesOn CalledExternal runtime checked ids` and byte `x`:
`EndToEnd.ReturnsFieldAtCalls` at `top`'s function, argument `.uint8 x`, field `0` and word
`x.toUInt32`. `topReturns_some` at `GeneratedRuntime runtime checked ids` (whose scalar-boxing and
constructor layers come from `DataRuntimeIncludes.dataRuntime`), from `stop`, moved to `runtime`
(`EndToEnd.ReturnsFieldAtCalls.of_includesOn`, through the kernel check
`Source.Claim.callsClosedCheck` at `functionIdentifiers`, and `CalledExternal` as the set of the
external functions that the four C functions call: their list, `Source.Claim.calledExternalList`,
is `lean_alloc_ctor` and `lean_ctor_set` by a kernel evaluation,
`Source.Claim.calledExternals_eq_of_check`). -/
theorem topReturnsField (runtime : Concrete.Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers)
    (includes : GeneratedRuntime.IncludesOn CalledExternal runtime checked ids) (x : UInt8) :
    EndToEnd.ReturnsFieldAtCalls checked runtime topLowered.function [.uint8 x] 0 x.toUInt32 := by
  have data := DataRuntimeIncludes.dataRuntime (ClosureRuntimeLayer.extend runtime) checked ids
  have called : CalledExternals checked functionIdentifiers = CalledExternal :=
    calledExternals_eq_of_check [ConstructorAllocation.external LP64ClightContext.context,
      ObjectSet.setterExternal LP64ClightContext.context] (by kernel_rfl) fun _ => by
        simp [CalledExternal]
  refine EndToEnd.ReturnsFieldAtCalls.of_includesOn (functions := functionIdentifiers) (ids := ids)
    (definitionNamesNodup_of programCertificate checked_input) (by kernel_rfl)
    (called ▸ includes) ⟨_, List.mem_cons_self .., lookup_topIdentifier⟩ ?_
  intro initialMemory continuation _
  obtain ⟨traces, finalMemory, block, run, -, -, -, -, field⟩ :=
    topReturns_some (GeneratedRuntime runtime checked ids) ids data.scalarBoxing data.constructor x
      initialMemory continuation
  exact ⟨traces, finalMemory, block, run, Memory.dereference_full_of_accessMode rfl field⟩

/--
**The `int (void)` entry that calls `top` and returns field `0` of the object runs to `x` at every
runtime with `IncludesOn CalledExternal`.** For every runtime interface `runtime`, identifier set
`ids` with `IncludesOn CalledExternal runtime checked ids`, byte `x`, entry identifier `entry` that
names no definition of `checked` and temporary `temp`: at every checked program whose input is
`checked.input` with `callFieldEntry` of `top`'s function on `x` at field `0` appended at `entry` as
its `main` (`int main(void) { t = top(x); return lean_unbox(lean_ctor_get(t, 0)); }`, the field read
inline), every initial state at `runtime` runs to a final state with result `x`
(`EndToEnd.RunsToFinal`). `EndToEnd.entryProgram_runs_field` from `topReturnsField`; the composite
environment of such a program is the one of `checked` (`buildCompositeEnvironment` is a function).
One program, `checked`; every runtime interface with `IncludesOn CalledExternal`, every `x`, `entry`
and `temp`.
-/
theorem topEntry_runs
    (runtime : Concrete.Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers)
    (includes : GeneratedRuntime.IncludesOn CalledExternal runtime checked ids)
    (x : UInt8) {entry temp : Clight.Ident}
    (fresh : entry ∉ checked.input.definitions.map Prod.fst) :
    ∀ program : CheckedProgram,
      program.input = EntryPointClight.zeroParameterProgram checked.input entry
        (EntryPointClight.callFieldEntry topIdentifier temp topLowered.function [.uint8 x] 0) →
      ∀ (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        EndToEnd.RunsToFinal program runtime state x.toUInt32 := by
  rintro ⟨_, composites, check⟩ rfl state initial
  obtain rfl : composites = checked.composites :=
    Except.ok.inj (check.symm.trans checked.compositeCheck)
  exact EndToEnd.entryProgram_runs_field (program := checked)
    (topReturnsField runtime ids includes x)
    (EndToEnd.mem_of_lookup lookup_topIdentifier)
    (definitionNamesNodup_of programCertificate checked_input) fresh
    (by rw [topLowered_parameterTypes]; rfl) (by exact rfl) (by decide) state initial

end

end CertiLean.EndToEnd.CallChain

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.WrapOf.Execution
import LeanCodegen.EndToEnd.IncludesFor
import LeanCodegen.EndToEnd.Runtime.ReturnsAt
import LeanCodegen.EndToEnd.Runtime.FieldEntry

/-!
# `wrapOf` at every runtime that meets the helper contracts at the external functions it calls

The C function of `wrapOf` calls the one of `wrap`, which calls three external functions of the
generated runtime: `lean_box_uint32`, `lean_alloc_ctor` and `lean_ctor_set` (`CalledExternal`,
the set computed from the two bodies by `calledExternals_eq`).
`IncludesFor runtime ids` is `GeneratedRuntime.IncludesOn CalledExternal runtime checked ids`:
`runtime` meets the helper contracts of the generated runtime at these three external functions,
and its other external calls are free (they may be absent, or differ from every rule of the
generated runtime).

* `calledExternals_eq`: the external functions that the C functions of `wrapOf` and `wrap`
  (`functionIdentifiers`) call (`Source.Claim.CalledExternals checked functionIdentifiers`,
  computed from the two bodies) are the three of `CalledExternal`, an instance of the general
  `Source.Claim.calledExternals_eq_of_check` (EndToEnd/IncludesFor.lean) at their list;
* `checked_variables_not_volatile`: no global variable of `checked` is volatile (a kernel check).
  The Rocq premise `Senv.block_is_volatile se b = false` of `lean_ctor_set`'s contract comes from
  the same check at the converted definitions (`program_of_lean_not_volatile`,
  audit/bridge/compose/ContractEntry.v), not from this theorem;
* `wrapOfReturns_some_of_includesFor`: `wrapOfReturns_some` at every runtime with
  `IncludesFor`. The run at the generated runtime over `runtime` is a run at `runtime`
  (`GeneratedRuntime.Steps.of_callsClosedCheck`, through the kernel check
  `Source.Claim.callsClosedCheck` at `functionIdentifiers`, under which they call only themselves
  and the external functions that `checked` defines at their callees, and `calledExternals_eq`),
  rebased onto every continuation (`ClightSemantics.Steps.rebase_returning`);
* `wrapOfReturns_some_restrict`: it at the generated runtime cut down to the three external
  functions (`GeneratedRuntime.restrict CalledExternal`), a runtime that has no external call at
  any other external function;
* `wrapOfEntry_runs`: the `int (void)` entry that calls `wrapOf` on `x` and returns field `0` of
  the object, `lean_unbox(lean_ctor_get(t, 0))` inline (`EntryPointClight.callFieldEntry`),
  appended to `checked` as its `main`, runs from every initial state to `x` at every runtime with
  `IncludesFor` (`EndToEnd.entryProgram_runs_field`), at every checked program with that input.

These are statements about the one program `checked` of `wrapOf`, for every runtime interface,
identifier set, word, memory and continuation (and, in `wrapOfEntry_runs`, every entry identifier
and temporary).
-/

namespace LeanCodegen.EndToEnd.WrapOf

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.Source.Claim (namedFundef CalledExternals DefinedFunctions
  calledExternals_eq_of_check)

noncomputable section

/-- The external functions that the call of `wrapOf`'s C function reaches: `lean_box_uint32`,
`lean_alloc_ctor` and `lean_ctor_set`. -/
def CalledExternal (external : Clight.ExternalFunction) : Prop :=
  external = ScalarBoxing.boxExternal LP64ClightContext.context .uint32 ∨
    external = ConstructorAllocation.external LP64ClightContext.context ∨
    external = ObjectSet.setterExternal LP64ClightContext.context

/-- `runtime` meets the helper contracts of `GeneratedRuntime _ checked ids` at the external
functions that `wrapOf` calls (`CalledExternal`); nothing is said about its other external
calls. -/
abbrev IncludesFor (runtime : Concrete.Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) : Prop :=
  GeneratedRuntime.IncludesOn CalledExternal runtime checked ids

/-- The C names of the functions of `wrapOf` and `wrap`. -/
def functionNames : List String :=
  [wrapOfFunction.definition.name, wrapFunction.definition.name]

/-- The CompCert identifiers of the C functions of `wrapOf` and `wrap`. -/
def functionIdentifiers : List Clight.Ident :=
  functionNames.map LP64ClightContext.sourceIdentifier

/-- `checked` defines the C function of `wrapOf` under its C name. -/
theorem namedFundef_wrapOf :
    namedFundef checked wrapOfFunction.definition.name =
      some (.internal wrapOfLowered.function) := by
  kernel_rfl

/-- **`CalledExternal` is the set computed from the bodies**: the external functions that `checked`
defines at the callees of the C functions of `wrapOf` and `wrap` (`Source.Claim.CalledExternals`)
are `lean_box_uint32`, `lean_alloc_ctor` and `lean_ctor_set`: their list
(`Source.Claim.calledExternalList`) is these three (a kernel evaluation), the instance of
`Source.Claim.calledExternals_eq_of_check`. -/
theorem calledExternals_eq : CalledExternals checked functionIdentifiers = CalledExternal :=
  calledExternals_eq_of_check [ScalarBoxing.boxExternal LP64ClightContext.context .uint32,
    ConstructorAllocation.external LP64ClightContext.context,
    ObjectSet.setterExternal LP64ClightContext.context] (by kernel_rfl) fun _ => by
      simp [CalledExternal]

/-- **No global variable of `checked` is volatile**: every variable that `checked` (the C program of
`wrapOf` and `wrap`) defines has `volatile = false` (a kernel check over its definitions), so each
is initialized readable or writable (`globalPermission`). The Rocq premise
`Senv.block_is_volatile se b = false` of `lean_ctor_set`'s contract, at every block `b` of the
global environment, is proved on the Rocq side from the same check at the converted definitions
(`program_of_lean_not_volatile`, audit/bridge/compose/ContractEntry.v), not imported from this
theorem. Scope: this one program. -/
theorem checked_variables_not_volatile :
    ∀ (name : Clight.Ident) (globalVariable : Clight.GlobVar Clight.CType),
      (name, .variable globalVariable) ∈ checked.input.definitions →
        globalVariable.volatile = false := by
  have check : (checked.input.definitions.all fun definition =>
      match definition.2 with
      | .variable globalVariable => !globalVariable.volatile
      | .function _ => true) = true := by
    kernel_rfl
  intro name globalVariable member
  simpa using List.all_eq_true.mp check _ member

/--
**The call of `wrapOf`'s generated C function returns `some x` at every runtime that meets the
helper contracts at `lean_box_uint32`, `lean_alloc_ctor` and `lean_ctor_set`** (`IncludesFor`),
whatever its other external calls are. For every runtime interface `runtime`, identifier set
`ids` with `IncludesFor runtime ids`, word `x`, memory and continuation, the call of `wrapOf`'s
function on `x` in the concrete Clight model of `runtime` returns to
`continuation.callContinuation` a pointer to the start of a valid block whose `int` at byte 0
(`m_rc`) reads `1`, whose 32-bit word at byte 4 reads `0x01010010` (`optionSome_header`), whose
packed header tag reads `1` and whose object field `0` holds `lean_box(x)`: `wrapOfReturns_some`
at `GeneratedRuntime runtime checked ids`, moved to `runtime`
(`GeneratedRuntime.Steps.of_callsClosedCheck`, through the kernel check
`Source.Claim.callsClosedCheck` at `functionIdentifiers` and `calledExternals_eq`).
-/
theorem wrapOfReturns_some_of_includesFor
    (runtime : Concrete.Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers)
    (includes : IncludesFor runtime ids)
    (x : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime)) :
    ∃ traces finalMemory block,
      ClightSemantics.Steps (clightModel checked runtime)
        (Clight1FunctionEntry checked runtime)
        (.calling (.internal wrapOfLowered.function) [.int x] continuation initialMemory)
        traces
        (.returning (.pointer block Offset.zero) continuation.callContinuation finalMemory) ∧
      finalMemory.validBlock block ∧
      finalMemory.load .int32 block 0 = some (.int 1) ∧
      finalMemory.load .int32 block 4 = some (.int 0x01010010) ∧
      Memory.dereference ProjectionHeaderClight.signedIntType finalMemory
        block Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
        (.int 1) ∧
      Memory.dereference (ProjectionHeaderClight.objectPointerType ids)
        finalMemory block (Layout.constructorObjectFieldOffset 0) .full
        (.long (taggedWord x.toNat)) := by
  have data := DataRuntimeIncludes.dataRuntime (ClosureRuntimeLayer.extend runtime) checked ids
  obtain ⟨traces, finalMemory, block, steps, facts⟩ :=
    wrapOfReturns_some (GeneratedRuntime runtime checked ids) ids data.scalarBoxing
      data.constructor x initialMemory .stop
  have member : DefinedFunctions checked functionIdentifiers wrapOfLowered.function :=
    ⟨_, List.mem_cons_self .., Source.Claim.lookup_of_namedFundef namedFundef_wrapOf⟩
  have moved := GeneratedRuntime.Steps.of_callsClosedCheck
    (definitionNamesNodup_of programCertificate checked_input) (by kernel_rfl)
    (calledExternals_eq ▸ includes) member steps
  exact ⟨traces, finalMemory, block,
    ClightSemantics.Steps.rebase_returning continuation (by exact trivial)
      (by simp [clightModel]) moved, facts⟩

/--
**`wrapOf` at a runtime with external calls at its three external functions only.**
`GeneratedRuntime.restrict CalledExternal base checked ids` has the external calls of the generated
runtime over `base` at `lean_box_uint32`, `lean_alloc_ctor` and `lean_ctor_set`, and no external
call at any other external function (no closure, reference-count, `lean_is_scalar` or
scalar-setter rule, and none of `base`): it differs from the generated runtime outside
`CalledExternal`. It meets `IncludesFor` (`GeneratedRuntime.includesOn_restrict`), so the run of
`wrapOfReturns_some_of_includesFor` is a run at it: for the one program `checked`, every base,
identifier set, word, memory and continuation.
-/
theorem wrapOfReturns_some_restrict
    (base : Concrete.Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers)
    (x : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel checked (GeneratedRuntime.restrict CalledExternal base checked ids))) :
    ∃ traces finalMemory block,
      ClightSemantics.Steps
        (clightModel checked (GeneratedRuntime.restrict CalledExternal base checked ids))
        (Clight1FunctionEntry checked (GeneratedRuntime.restrict CalledExternal base checked ids))
        (.calling (.internal wrapOfLowered.function) [.int x] continuation initialMemory)
        traces
        (.returning (.pointer block Offset.zero) continuation.callContinuation finalMemory) ∧
      finalMemory.validBlock block ∧
      finalMemory.load .int32 block 0 = some (.int 1) ∧
      finalMemory.load .int32 block 4 = some (.int 0x01010010) ∧
      Memory.dereference ProjectionHeaderClight.signedIntType finalMemory
        block Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
        (.int 1) ∧
      Memory.dereference (ProjectionHeaderClight.objectPointerType ids)
        finalMemory block (Layout.constructorObjectFieldOffset 0) .full
        (.long (taggedWord x.toNat)) :=
  wrapOfReturns_some_of_includesFor _ ids
    (GeneratedRuntime.includesOn_restrict CalledExternal base checked ids) x initialMemory
    continuation

/--
**The `int (void)` entry that calls `wrapOf` and returns field `0` of the object runs to `x` at
every runtime with `IncludesFor`.** For every runtime interface `runtime`, identifier set `ids`
with `IncludesFor runtime ids`, word `x`, entry identifier `entry` that names no definition of
`checked` and temporary `temp`: at every checked program whose input is `checked.input` with
`callFieldEntry` of `wrapOf`'s function on `x` at field `0` appended at `entry` as its `main`
(`int main(void) { t = wrapOf(x); return lean_unbox(lean_ctor_get(t, 0)); }`, the field read
inline), every initial state at `runtime` runs to a final state with result `x`
(`EndToEnd.RunsToFinal`). `EndToEnd.entryProgram_runs_field` from
`wrapOfReturns_some_of_includesFor`; the composite environment of such a program is the one of
`checked` (`buildCompositeEnvironment` is a function). One program, `checked`; every runtime
interface with `IncludesFor`, every `x`, `entry` and `temp`.
-/
theorem wrapOfEntry_runs
    (runtime : Concrete.Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers)
    (includes : IncludesFor runtime ids)
    (x : UInt32) {entry temp : Clight.Ident}
    (fresh : entry ∉ checked.input.definitions.map Prod.fst) :
    ∀ program : CheckedProgram,
      program.input = EntryPointClight.zeroParameterProgram checked.input entry
        (EntryPointClight.callFieldEntry
          (LP64ClightContext.sourceIdentifier wrapOfFunction.definition.name) temp
          wrapOfLowered.function [.uint32 x] 0) →
      ∀ (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        EndToEnd.RunsToFinal program runtime state x := by
  rintro ⟨_, composites, check⟩ rfl state initial
  obtain rfl : composites = checked.composites :=
    Except.ok.inj (check.symm.trans checked.compositeCheck)
  have member : (LP64ClightContext.sourceIdentifier wrapOfFunction.definition.name,
      .function (.internal wrapOfLowered.function)) ∈ checked.input.definitions :=
    EndToEnd.mem_of_lookup (Source.Claim.lookup_of_namedFundef namedFundef_wrapOf)
  have returns : EndToEnd.ReturnsFieldAtCalls checked runtime wrapOfLowered.function [.uint32 x]
      0 x := by
    intro initialMemory continuation _
    obtain ⟨traces, finalMemory, block, run, -, -, -, -, field⟩ :=
      wrapOfReturns_some_of_includesFor runtime ids includes x initialMemory continuation
    exact ⟨traces, finalMemory, block, run, Memory.dereference_full_of_accessMode rfl field⟩
  exact EndToEnd.entryProgram_runs_field (program := checked) returns member
    (definitionNamesNodup_of programCertificate checked_input) fresh
    (by rw [wrapOfLowered_parameters]; rfl) (by exact rfl) (by decide) state initial

end

end LeanCodegen.EndToEnd.WrapOf

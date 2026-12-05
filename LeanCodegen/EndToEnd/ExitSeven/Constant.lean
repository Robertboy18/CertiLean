/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.ExitSeven.Run

/-!
# The runtime calls of `ExitSeven`'s boxed constant

The module initializer of `ExitSeven` computes `main._boxed_const_1` by
`lean_box_uint32(7)`, stores it in `lp_leanCodegen_main___boxed__const__1` and
passes it to `lean_mark_persistent`. In `runtimeInterface`:

* `boxUInt32_external`: `lean_box_uint32(7)` returns the tagged word of `7`
  with no event and memory unchanged (the rule of `ScalarBoxingRuntimeLayer`
  in the dispatcher);
* `markPersistent_external`: `lean_mark_persistent` on that tagged word returns
  with no event and memory unchanged (the scalar rule of the generated-main
  layer).

Its global `lp_leanCodegen_main___boxed__const__1`:

* `boxedConstantVariable`: the Clight variable of the global, a writable,
  non-volatile `lean_object *` cell of 8 bytes initialized to zero;
* `boxedConstant_lookup` and `boxedConstant_mem`: the adapted program defines it
  (the kernel evaluates the lookup of its name in the assembled program);
* `boxedConstantResolution`: from the locals of the module initializer's entry,
  the global resolves to its block and that variable in the concrete model of
  `runtimeInterface`;
* `boxedConstant_writable_of_programMemoryBaseline`: in a memory that preserves
  the blocks of the initialized adapted program, the block is valid and its
  cell is writable as an `int64` in the memory after the initializer's entry.
-/

namespace LeanCodegen.EndToEnd.ExitSeven

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.CompCert.V318.Concrete.Runtime (taggedWord)

/-- `lean_box_uint32(7)` in `runtimeInterface` returns the tagged word of `7` with no event and
memory unchanged, in every memory. -/
theorem boxUInt32_external (memory : Memory.State) :
    runtimeInterface.externalCall
      (ScalarBoxing.boxExternal LP64ClightContext.context .uint32)
      [.int 7] memory runtimeInterface.emptyTrace (.long (taggedWord (7 : UInt32).toNat))
      memory :=
  dataRuntimeIncludes.scalarBoxing.call (.uint32 rfl rfl rfl rfl rfl)

/-- `lean_mark_persistent` on the tagged word of `7` in `runtimeInterface` returns with no event
and memory unchanged, in every memory. -/
theorem markPersistent_external (memory : Memory.State) :
    runtimeInterface.externalCall
      (Runtime.GeneratedMain.markPersistentExternal LP64ClightContext.context)
      [.long (taggedWord (7 : UInt32).toNat)] memory runtimeInterface.emptyTrace .undefined
      memory :=
  Runtime.GeneratedMain.call_external (.markPersistentScalar memory (by decide))

/-- The Clight identifier of the global `lp_leanCodegen_main___boxed__const__1`. -/
def boxedConstantIdentifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier "lp_leanCodegen_main___boxed__const__1"

/-- `clightContext` gives `lp_leanCodegen_main___boxed__const__1` the identifier
`boxedConstantIdentifier`. -/
theorem boxedConstantIdentifier_eq :
    clightContext.identifier "lp_leanCodegen_main___boxed__const__1" =
      some boxedConstantIdentifier := by
  kernel_rfl

/-- The Clight variable of `lp_leanCodegen_main___boxed__const__1`: a `lean_object *` cell of 8
bytes initialized to zero, neither read-only nor volatile. -/
def boxedConstantVariable : Clight.GlobVar Clight.CType where
  info := GeneratedMain.objectPointerType clightContext
  initializers := [.space 8]
  readonly := false
  volatile := false

/-- The assembled program defines `lp_leanCodegen_main___boxed__const__1` as the variable
`boxedConstantVariable`; the kernel evaluates the lookup by name. -/
theorem boxedConstant_lookup :
    executable.assembled.program.definitions.lookup boxedConstantIdentifier =
      some (.variable boxedConstantVariable) := by
  kernel_rfl

/-- The adapted program defines the global `lp_leanCodegen_main___boxed__const__1` with variable
`boxedConstantVariable`. -/
theorem boxedConstant_mem :
    (boxedConstantIdentifier, .variable boxedConstantVariable) ∈ adapter.program.definitions :=
  adapter.originalDefinition_mem (mem_of_lookup boxedConstant_lookup)

/-- From the locals of the module initializer's entry in `callMemory`, the global
`lp_leanCodegen_main___boxed__const__1` resolves, in the concrete model of `runtimeInterface`, to
its symbol block with variable `boxedConstantVariable`: no local of the initializer has its
identifier. -/
noncomputable def boxedConstantResolution (callMemory : Memory.State) :
    LeanObjectTagClight.GlobalVariableResolution (clightModel adaptedProgram runtimeInterface)
      (runtimeConfiguration.lp64_initializerEntry adaptedProgram initializerData
        callMemory).allocationResources.locals
      boxedConstantIdentifier boxedConstantVariable :=
  (Laws.globalVariableEnvironment adaptedProgram runtimeInterface).resolveVariableMember
    adapter.definitionNamesNodup boxedConstant_mem _
    ((runtimeConfiguration.lp64_initializerEntry adaptedProgram initializerData
      callMemory).allocationResources.localAbsentOfSourceName boxedConstantIdentifier_eq
      (by decide) (by decide))

/-- In a memory `callMemory` that preserves the blocks of the initialized adapted program, the
block of `lp_leanCodegen_main___boxed__const__1` is valid, and in the memory after the module
initializer's entry its 8-byte cell is writable as an `int64`. -/
theorem boxedConstant_writable_of_programMemoryBaseline {callMemory : Memory.State}
    (baseline : Global.ProgramMemoryBaseline adaptedProgram.input callMemory) :
    callMemory.validBlock (boxedConstantResolution callMemory).block ∧
      (runtimeConfiguration.lp64_initializerEntry adaptedProgram initializerData
          callMemory).entryMemory.validAccess .int64 (boxedConstantResolution callMemory).block 0
          .writable = true := by
  obtain ⟨block, symbol, valid, writable⟩ :=
    baseline.validAccess_writable boxedConstantIdentifier boxedConstantVariable .int64 rfl rfl
      rfl rfl adapter.definitionNamesNodup boxedConstant_mem
  have block_eq :
      ∀ {program runtime locals}
        (resolution : LeanObjectTagClight.GlobalVariableResolution (clightModel program runtime)
          locals boxedConstantIdentifier boxedConstantVariable),
        (Global.ofProgram program.input).findSymbol boxedConstantIdentifier = some block →
          resolution.block = block :=
    fun resolution symbol => Option.some.inj (resolution.symbol.symm.trans symbol)
  rw [block_eq (boxedConstantResolution callMemory) symbol]
  exact ⟨valid,
    ((runtimeConfiguration.lp64_initializerEntry_agreesAt adaptedProgram initializerData
      valid).validAccess .int64 0 .writable).symm.trans writable⟩

end LeanCodegen.EndToEnd.ExitSeven

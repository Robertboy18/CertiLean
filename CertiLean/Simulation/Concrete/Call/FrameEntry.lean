/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.InitMem.Preserved
public import CertiLean.Simulation.Concrete.Call.Frame
public import CertiLean.Simulation.Concrete.HeapImage

/-!
# The complete-program frame across a call

`Global.ProgramLocalFrameBaseline program runtime locals memory` holds when `memory` preserves the
initialized memory of the complete program and every block of `locals` is fresh with respect to
it. Steps that read generated globals, such as the decimal string of `lean_cstr_to_nat`, use it.
This module gives it at the entry of a call and keeps the memory baseline after the return, for every
program and runtime:

* `ProgramMemoryBaseline.localFrameOfEntry`: at the entry of a callee. The concrete
  `function_entry1` preserves every block of the caller's memory and allocates the callee's locals
  at or beyond its frontier (`functionEntry1_frame`), so the callee's locals are fresh with respect
  to the initialized memory below the caller's memory.
* `ProgramMemoryBaseline.preserveReserved`: after the call returns. A memory that preserves the
  blocks valid in the initialized memory, as the `reserved` blocks of a framed callee
  (`State.PreservesReservedBlocks`), keeps the memory baseline.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/--
At the entry of a callee by the concrete `function_entry1` from a memory that preserves the
initialized complete-program memory, the callee's locals and entry memory have the
complete-program frame: the entry memory preserves the initialized memory, and every local block
of the callee lies at or beyond the caller's frontier, so it is not valid in the initialized
memory.
-/
def ProgramMemoryBaseline.localFrameOfEntry
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {function : Clight.Function}
    {arguments : List Value}
    {callerMemory entryMemory : Memory.State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (baseline : ProgramMemoryBaseline program.input callerMemory)
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel program runtime)
        (allocator program runtime) function arguments callerMemory locals
        temps entryMemory) :
    ProgramLocalFrameBaseline program runtime locals entryMemory where
  initialMemory := baseline.initialMemory
  initialized := baseline.initialized
  preservation := baseline.preservation.trans (Runtime.functionEntry1_frame entry).1
  localFresh := fun lookup valid => by
    have callerValid := baseline.preservation.validBlock valid
    have beyond := (Runtime.functionEntry1_frame entry).2 ⟨_, _, lookup⟩
    unfold Memory.State.validBlock at callerValid
    omega

/--
A memory change that preserves the blocks valid in the initialized complete-program memory keeps
the complete-program memory baseline.
-/
def ProgramMemoryBaseline.preserveReserved
    {input : Clight.ProgramInput}
    {earlier later : Memory.State}
    (baseline : ProgramMemoryBaseline input earlier)
    (preserved :
      earlier.PreservesReservedBlocks
        (fun block => baseline.initialMemory.validBlock block) later) :
    ProgramMemoryBaseline input later where
  initialMemory := baseline.initialMemory
  initialized := baseline.initialized
  preservation := {
    frontierMonotone :=
      Nat.le_trans baseline.preservation.frontierMonotone preserved.frontierMonotone
    agrees := fun block valid =>
      (baseline.preservation.agrees block valid).trans (preserved.agrees block valid)
  }

end CertiLean.CompCert.V318.Concrete.Global

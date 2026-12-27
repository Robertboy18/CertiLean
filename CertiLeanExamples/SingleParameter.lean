/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.ParameterEntry

/-!
# The entry of a generated function with one parameter

`FunctionEntry1.singleParameter_readback`: after CompCert's `function_entry1` of a function whose
only parameter has a by-value type, the parameter's local block holds the argument, when the
argument is canonical for that type. It is the one-parameter case of `BindParameters.readback`
(EndToEnd/ParameterEntry.lean), without its injectivity and distinctness hypotheses: no later
store can overwrite the one parameter.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- After `function_entry1` of a function with one by-value parameter, the parameter's local
block holds the argument. -/
theorem FunctionEntry1.singleParameter_readback
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {allocator : ClightSemantics.LocalAllocator (clightModel program runtime)}
    {function : Clight.Function} {identifier : Clight.Ident} {type : Clight.CType}
    {chunk : Clight.MemoryChunk} {argument : Value}
    (parameters : function.parameters = [(identifier, type)])
    (access : accessMode type = .byValue chunk)
    (canonical : Scalar.CanonicalFor type argument)
    {initialMemory entryMemory : Memory.State}
    {entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel program runtime) allocator function [argument]
        initialMemory entryLocals entryTemps entryMemory) :
    ∃ block, entryLocals identifier = some (block, type) ∧
      Memory.dereference type entryMemory block Offset.zero .full argument := by
  cases entry with
  | intro _ _ _ binding _ =>
      rw [parameters] at binding
      cases binding with
      | cons _ _ _ _ _ _ block _ _ lookup assignment tail =>
          cases tail
          exact ⟨block, lookup, Memory.assign_readback_of_canonical access canonical assignment⟩

end CertiLean.EndToEnd

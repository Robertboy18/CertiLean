/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.CompCert.V318.Semantics.Step

/-!
# The retired specializations of local allocation and parameter binding

`AllocateVariables.preservesLookup` (CompCert/V318/Semantics/Eval.lean) holds for any lookup
result, so it covers the retired `AllocateVariables.preservesAbsence`. The invariant law of the
retired `BindParameters.preservesMemoryInvariant` is the special case of
`BindParameters.preservesMemoryInvariantWithLookup` that ignores the lookup. The `example`s below
state `preservesLookup` for a present lookup, `preservesAbsence` and `preservesMemoryInvariant`,
each proved by one application of the general lemma.

The retired `FunctionEntry1.parameterLookup` is the parameter case of `FunctionEntry1.localLookup`
(CompCert/V318/Semantics/Step.lean); the last `example` is its statement, proved by `localLookup`.
-/

namespace LeanCodegenTest.CompCert.LocalAllocation

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.ClightSemantics

/-- The statement of `AllocateVariables.preservesLookup` for a present lookup. -/
example
    {model : Model}
    {allocator : LocalAllocator model}
    {initialLocals finalLocals : LocalEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {variables : List (Clight.Ident × Clight.CType)}
    (allocation :
      AllocateVariables model allocator initialLocals initialMemory
        variables finalLocals finalMemory)
    {query : Clight.Ident}
    {binding : model.Block × Clight.CType}
    (hlookup :
      initialLocals query = some binding)
    (habsent :
      query ∉ variables.map Prod.fst) :
    finalLocals query = some binding :=
  allocation.preservesLookup hlookup habsent

/-- The statement of the retired `AllocateVariables.preservesAbsence`. -/
example
    {model : Model}
    {allocator : LocalAllocator model}
    {initialLocals finalLocals : LocalEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {variables : List (Clight.Ident × Clight.CType)}
    (allocation :
      AllocateVariables model allocator initialLocals initialMemory
        variables finalLocals finalMemory)
    {query : Clight.Ident}
    (hlookup :
      initialLocals query = none)
    (habsent :
      query ∉ variables.map Prod.fst) :
    finalLocals query = none :=
  allocation.preservesLookup hlookup habsent

/-- The statement of the retired `BindParameters.preservesMemoryInvariant`. -/
example
    {model : Model}
    {locals : LocalEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {parameters : List (Clight.Ident × Clight.CType)}
    {values : List model.Value}
    (binding :
      BindParameters model locals initialMemory
        parameters values finalMemory)
    (invariant : model.Memory → Prop)
    (preserved :
      ∀ {memory assignedMemory : model.Memory}
        {type : Clight.CType}
        {block : model.Block}
        {value : model.Value},
        model.assign type memory block model.zeroOffset
            model.fullBitfield value assignedMemory →
        invariant memory →
        invariant assignedMemory)
    (initial : invariant initialMemory) :
    invariant finalMemory :=
  binding.preservesMemoryInvariantWithLookup invariant
    (fun _ assignment => preserved assignment) initial

/-- The statement of the retired `FunctionEntry1.parameterLookup`: every generated parameter receives
an exact block-and-type lookup under `function_entry1`. -/
example
    {model : Model}
    {allocator : LocalAllocator model}
    {function : Clight.Function}
    {arguments : List model.Value}
    {initialMemory finalMemory : model.Memory}
    {locals : LocalEnvironment model}
    {temps : TempEnvironment model}
    (entry :
      FunctionEntry1 model allocator function arguments initialMemory
        locals temps finalMemory)
    {identifier : Clight.Ident}
    {type : Clight.CType}
    (member :
      (identifier, type) ∈ function.parameters) :
    ∃ block,
      locals identifier = some (block, type) :=
  entry.localLookup (List.mem_append_left function.variables member)

end LeanCodegenTest.CompCert.LocalAllocation

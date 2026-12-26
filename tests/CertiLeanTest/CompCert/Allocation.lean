/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.CompCert.V318.Concrete.Model
import CertiLean.CompCert.V318.Semantics.Step

section

/-!
# The initial-memory premise is the readiness of the definition list

`InitialMemoryReady` is an abbreviation of `DefinitionsInitializersReady` on the completed global
environment. The first example is the exact statement of the retired
`initialMemoryReady_iff_definitionsInitializersReady`; the second is the old definition of
`InitialMemoryReady` (every variable's initializers aligned from offset 0, every address they take
resolved), equivalent to the new one, so the premise did not change.
-/

namespace CertiLeanTest.CompCert.InitialMemoryReady

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Global

example (program : Clight.ProgramInput) :
    InitialMemoryReady program ↔
      DefinitionsInitializersReady
        (ofProgram program) program.definitions :=
  Iff.rfl

example (program : Clight.ProgramInput) :
    InitialMemoryReady program ↔
      let environment := ofProgram program
      ∀ identifier globalVariable,
        (identifier, .variable globalVariable) ∈ program.definitions →
          InitDataListAligned 0 globalVariable.initializers ∧
            InitDataAddressesResolved
              environment globalVariable.initializers := by
  constructor
  · intro ready _ identifier globalVariable member
    exact ready
      (identifier, .variable globalVariable) member
  · intro ready entry member
    rcases entry with ⟨identifier, definition⟩
    cases definition with
    | function function =>
        trivial
    | «variable» globalVariable =>
        exact ready identifier globalVariable member

end CertiLeanTest.CompCert.InitialMemoryReady

end

section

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

namespace CertiLeanTest.CompCert.LocalAllocation

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics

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

end CertiLeanTest.CompCert.LocalAllocation

end

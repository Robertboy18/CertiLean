/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Entry.Ordinary
public import CertiLeanExamples.SingleParameter
public import CertiLean.Simulation.Concrete.RootEntry

/-!
# The root and the call of a generated function with one parameter

The statement and two steps that the closed theorems of the one-parameter examples
(`EndToEnd.EmptyByte`, `EndToEnd.ToneOf`) share:

- `SingleParameterRootInvariant`: the root runtime invariant after every `function_entry1` of a
  generated function on one argument, the statement of `EmptyByte.rootInvariant` and
  `ToneOf.rootInvariant`.
- `AllocationRootRuntimeInvariant.ofSingleParameterEntry`: after CompCert's `function_entry1` of
  a function whose only parameter `(identifier, type)` is by value, called on a canonical
  argument, the root runtime invariant holds at a source state with an empty heap, from the read
  of the source parameter out of the parameter's local block
  (`FunctionEntry1.singleParameter_readback`).
- `BodyCertificate.exists_steps_of_singleParameter`: the call of such a function on one argument
  takes Clight steps to a state related to the source result, when every function entry of the
  call has a body certificate; the function entry exists (`Laws.functionEntry_nonempty`).
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- The root runtime invariant at the `function_entry1` of a generated function whose only
parameter `(identifier, type)` is by value, called on an argument canonical for `type`, at a
source state with an empty heap and no allocated address: the captured reads at the root come
from `reads`, applied to the parameter's local block, which holds the argument. -/
theorem AllocationRootRuntimeInvariant.ofSingleParameterEntry
    {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {sourceState : CertiLean.Runtime.State}
    {code : Code .impure}
    {parameter : Param .impure}
    {identifier : Clight.Ident}
    {type : Clight.CType}
    {chunk : Clight.MemoryChunk}
    {argument : Value}
    {initialMemory entryMemory : Memory.State} {digits : DigitTable}
    {entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (parameters : function.parameters = [(identifier, type)])
    (access : accessMode type = .byValue chunk)
    (canonical : Scalar.CanonicalFor type argument)
    (heap_eq : sourceState.heap = CertiLean.Runtime.Heap.empty)
    (next_eq : sourceState.next = 0)
    (globals : GlobalInfo)
    (globalsCovered : Readiness.ContextCoversGlobals directContext globals)
    (ready : CodeReady globals RuntimeLimits.lean64 (Scope.empty.addParams [parameter]) code)
    (origins :
      ParameterVariableData
        (LocalBindingOrigin directContext LP64ClightContext.context loweringState) [parameter])
    (reads :
      ∀ block, entryLocals identifier = some (block, type) →
        Memory.dereference type entryMemory block Offset.zero .full argument →
          ScopedCapturedReadBoundary program runtime directContext
            (Scope.empty.addParams [parameter]) loweringState entryLocals entryTemps
            (BlockAllocation.entry entryMemory.nextBlock digits) entryMemory sourceState)
    (loweringIdentifiers : loweringState.SourceIdentifiersAgree LP64ClightContext.context)
    (localNamesInjective : LocalNamesInjective directContext)
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel program runtime) (allocator program runtime)
        function [argument] initialMemory entryLocals entryTemps entryMemory) :
    AllocationRootRuntimeInvariant program runtime projectionIds directContext function
      loweringState entryLocals entryTemps (BlockAllocation.entry entryMemory.nextBlock digits)
      entryMemory JoinEnv.empty sourceState code := by
  obtain ⟨block, lookup, stored⟩ :=
    FunctionEntry1.singleParameter_readback parameters access canonical entry
  exact
    AllocationRootRuntimeInvariant.ofFunctionEntry [parameter]
      (GeneratedFunctionStateRelation.ofEmptyHeap heap_eq next_eq
        (Memory.functionEntry_localAllocationInvariant _ _ entry))
      globals globalsCovered ready origins (reads block lookup stored)
      { loweringIdentifiers := loweringIdentifiers
        localNamesInjective := localNamesInjective
        localBlocksInjective := Laws.functionEntryLocalBlocksInjective program runtime entry
        functionAllocation :=
          ⟨allocator program runtime, [argument], initialMemory, entryTemps, entryMemory, entry⟩ }

/--
The root runtime invariant of the generated function `function` of `program` at its entry on one
argument: for every runtime interface, every table of digits, every choice of the projection-helper
identifiers and every `v`, after CompCert's `function_entry1` of `function` on `[argument v]` from
any memory, `AllocationRootRuntimeInvariant` holds at the entry locals, temporaries and memory, in
the entry allocation, at the lowering state `loweringState`, from the source state `sourceState v` with no
join point, for the body `code`. `AllocationRootRuntimeInvariant.ofSingleParameterEntry` proves it
for a by-value parameter.
-/
def SingleParameterRootInvariant {α : Type} (program : CheckedProgram)
    (directContext : Direct.Context) (function : Clight.Function)
    (loweringState : ToClight.State) (argument : α → Value)
    (sourceState : α → CertiLean.Runtime.State) (code : Code .impure) : Prop :=
  ∀ {runtime : Concrete.Runtime.Interface} {digits : DigitTable}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {v : α} {initialMemory entryMemory : Memory.State}
    {entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps : ClightSemantics.TempEnvironment (clightModel program runtime)},
    ClightSemantics.FunctionEntry1 (clightModel program runtime) (allocator program runtime)
        function [argument v] initialMemory entryLocals entryTemps entryMemory →
      AllocationRootRuntimeInvariant program runtime projectionIds directContext function
        loweringState entryLocals entryTemps (BlockAllocation.entry entryMemory.nextBlock digits)
        entryMemory JoinEnv.empty (sourceState v) code

/-- The call of a generated function whose only parameter `(identifier, type)` is by value and
whose parameter and variable names are distinct, on one argument, in the concrete Clight1 model,
takes Clight steps to a state related to the source result, when every function entry of the
call has a body certificate and the emitted definition has no statement before `_start`. -/
theorem BodyCertificate.exists_steps_of_singleParameter
    {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface}
    {rt : RuntimeModel}
    {Root : Sort _}
    {relation :
      ClightSemantics.LocalEnvironment (clightModel program runtime) → Root → ExecResult rt →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {code : Code .impure}
    {sourceResult : ExecResult rt}
    {emitted :
      EmittedFunctionStartPlacement directContext code clightContext lowered continuation}
    {identifier : Clight.Ident}
    {type : Clight.CType}
    {argument : Value}
    {initialMemory : Memory.State}
    (parameters : lowered.function.parameters = [(identifier, type)])
    (byValue : ClightSemantics.ByValueType type)
    (namesNodup :
      ((lowered.function.parameters ++ lowered.function.variables).map Prod.fst).Nodup)
    (certificate :
      ∀ {entryLocals entryTemps entryMemory},
        Clight1FunctionEntry program runtime lowered.function [argument] initialMemory
            entryLocals entryTemps entryMemory →
          ∃ root,
            Nonempty
              (BodyCertificate (relation entryLocals root) directContext clightContext
                (Clight1FunctionEntry program runtime) lowered continuation entryLocals
                entryTemps entryMemory sourceJoins sourceState code sourceResult emitted))
    (outerEmpty : emitted.surfaceOuterBefore = []) :
    ∃ entryLocals root traces targetState,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal lowered.function) [argument] continuation initialMemory)
          traces targetState ∧
        relation entryLocals root sourceResult targetState :=
  BodyCertificate.exists_steps
    (Laws.functionEntry_nonempty program runtime lowered.function [argument] initialMemory
      namesNodup
      (by
        rw [parameters]
        intro candidate member
        simp only [List.mem_singleton] at member
        subst member
        exact byValue)
      (by rw [parameters]; rfl))
    certificate outerEmpty

end CertiLean.EndToEnd

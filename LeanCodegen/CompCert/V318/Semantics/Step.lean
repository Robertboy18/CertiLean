/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
SPDX-License-Identifier: LGPL-3.0-or-later
This file transcribes definitions of CompCert 3.18 (cfrontend/Clight.v),
Copyright Institut National de Recherche en Informatique et en Automatique (INRIA),
which INRIA distributes under the GNU Lesser General Public License 2.1 or later. This
file is distributed under the GNU Lesser General Public License 3.0 or later; see
LICENSES/LGPL-3.0-or-later.txt and NOTICE.
Authors: Robert Joseph George
-/

import LeanCodegen.CompCert.V318.Semantics.Eval

/-!
# Clight function entry and the transition relation

The two function-entry relations of CompCert 3.18 and the small-step Clight transition.
`FunctionEntry1` is `function_entry1`, where parameters and automatic variables are
allocated as memory locals and parameter values are then stored into their blocks. The
module derives exact local, parameter and variable lookups and the absence of undeclared
identifiers from a derivation, packages the completed allocation phase as
`FunctionEntry1LocalAllocation`, and proves parameter readback, including the singleton
boxed `_args` parameter and the writability of by-value locals after it is bound.

It also states the entry properties CompCert supplies as separate laws (distinct local
blocks, fresh local blocks distinct from earlier valid blocks, pointer-local store
availability), defines `FunctionEntry2` (`function_entry2`, where parameters become
temporaries after `SimplLocals`), and gives `Step`, the transition shape for
assignments, temporaries, calls, builtins, sequences, conditionals, loops, returns,
switches, labels, `goto`, function entry and return.
-/

namespace LeanCodegen.CompCert.V318.ClightSemantics

open LeanCodegen.CompCert.V318

/--
CompCert 3.18 `Clight.function_entry1`: parameters and automatic variables
are allocated as memory locals, then parameter values are stored into their
blocks.
-/
inductive FunctionEntry1
    (model : Model)
    (allocator : LocalAllocator model)
    (function : Clight.Function)
    (arguments : List model.Value)
    (initialMemory : model.Memory)
    (locals : LocalEnvironment model)
    (temps : TempEnvironment model)
    (finalMemory : model.Memory) : Prop where
  | intro
      (allocatedMemory : model.Memory)
      (namesNodup :
        ((function.parameters ++ function.variables).map Prod.fst).Nodup)
      (allocation :
        AllocateVariables model allocator
          (emptyLocalEnvironment model) initialMemory
          (function.parameters ++ function.variables)
          locals allocatedMemory)
      (parameters :
        BindParameters model locals allocatedMemory
          function.parameters arguments finalMemory)
      (temporaries :
        temps = createUndefinedTemps model function.temporaries) :
      FunctionEntry1 model allocator function arguments initialMemory
        locals temps finalMemory

section Lookups

variable {model : Model} {allocator : LocalAllocator model} {function : Clight.Function}
  {arguments : List model.Value} {initialMemory finalMemory : model.Memory}
  {locals : LocalEnvironment model} {temps : TempEnvironment model}
  (entry : FunctionEntry1 model allocator function arguments initialMemory locals temps finalMemory)
include entry

/--
`function_entry1` determines a concrete local block for every generated
parameter or automatic variable.
-/
theorem FunctionEntry1.localLookup {identifier : Clight.Ident} {type : Clight.CType}
    (member : (identifier, type) ∈ function.parameters ++ function.variables) :
    ∃ block, locals identifier = some (block, type) := by
  cases entry with
  | intro allocatedMemory namesNodup allocation parameters temporaries =>
      exact allocation.lookupOfMember namesNodup member

/--
Every generated automatic variable receives an exact block-and-type lookup
under `function_entry1`.
-/
theorem FunctionEntry1.variableLookup {identifier : Clight.Ident} {type : Clight.CType}
    (member : (identifier, type) ∈ function.variables) :
    ∃ block, locals identifier = some (block, type) :=
  entry.localLookup (List.mem_append_right function.parameters member)

/--
An identifier absent from the complete parameter-and-variable declaration
list remains absent from the local environment constructed by
`function_entry1`.
-/
theorem FunctionEntry1.localAbsent {identifier : Clight.Ident}
    (absent : identifier ∉ (function.parameters ++ function.variables).map Prod.fst) :
    locals identifier = none := by
  cases entry with
  | intro allocatedMemory namesNodup allocation parameters temporaries =>
      exact allocation.preservesLookup rfl absent

end Lookups

/--
The exact function-entry allocation witness retained after the parameter and
variable allocation phase has completed.

Packaging the transient allocator, argument, temporary-environment, and
memory indices lets later execution proofs recover local-variable allocation
from the real `function_entry1` derivation without postulating a separate
lookup oracle.
-/
def FunctionEntry1LocalAllocation
    (model : Model)
    (function : Clight.Function)
    (locals : LocalEnvironment model) : Prop :=
  ∃ (allocator : LocalAllocator model)
      (arguments : List model.Value)
      (initialMemory : model.Memory)
      (temps : TempEnvironment model)
      (finalMemory : model.Memory),
    FunctionEntry1 model allocator function arguments initialMemory
      locals temps finalMemory

namespace FunctionEntry1LocalAllocation

variable {model : Model} {function : Clight.Function} {locals : LocalEnvironment model}
  (allocation : FunctionEntry1LocalAllocation model function locals)
include allocation

/--
Recover the block allocated to any exact generated function parameter or
automatic variable from the retained `function_entry1` derivation.
-/
theorem localLookup {identifier : Clight.Ident} {type : Clight.CType}
    (member : (identifier, type) ∈ function.parameters ++ function.variables) :
    ∃ block, locals identifier = some (block, type) :=
  let ⟨_, _, _, _, _, entry⟩ := allocation
  entry.localLookup member

/--
Recover the block allocated to an exact generated function variable from the
retained `function_entry1` derivation.
-/
theorem variableLookup {identifier : Clight.Ident} {type : Clight.CType}
    (member : (identifier, type) ∈ function.variables) :
    ∃ block, locals identifier = some (block, type) :=
  allocation.localLookup (List.mem_append_right function.parameters member)

/--
Recover absence of an identifier not declared by the function from the
retained `function_entry1` allocation witness.
-/
theorem localAbsent {identifier : Clight.Ident}
    (absent : identifier ∉ (function.parameters ++ function.variables).map Prod.fst) :
    locals identifier = none :=
  let ⟨_, _, _, _, _, entry⟩ := allocation
  entry.localAbsent absent

end FunctionEntry1LocalAllocation

/--
For a selected scalar incoming argument, `function_entry1` derives both its
exact local binding and its final-memory readback after all parameters have
been initialized.
-/
theorem FunctionEntry1.parameterDereference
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
    (separation : AssignmentSeparation model)
    (blocksInjective : locals.BlocksInjective)
    {identifier : Clight.Ident}
    {type : Clight.CType}
    {value : model.Value}
    (member :
      ParameterValueMember identifier type value
        function.parameters arguments)
    (readback :
      AssignmentReadback model type value) :
    ∃ block,
      locals identifier = some (block, type) ∧
      model.dereference type finalMemory block model.zeroOffset
        model.fullBitfield value := by
  cases entry with
  | intro allocatedMemory namesNodup allocation parameters temporaries =>
      have appendNamesNodup :
          ((function.parameters.map Prod.fst) ++
            (function.variables.map Prod.fst)).Nodup := by
        simpa only [List.map_append] using namesNodup
      exact parameters.dereferenceOfMember
        (List.nodup_append.mp appendNamesNodup).1
        separation blocksInjective member readback

/--
For the boxed entry point, the parameter list is exactly the
singleton `_args` pointer. Its final read therefore follows directly from
that one assignment and does not require a preservation argument for later
parameter stores.
-/
theorem FunctionEntry1.singletonParameterDereference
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
    {value : model.Value}
    (parameters_eq :
      function.parameters = [(identifier, type)])
    (arguments_eq :
      arguments = [value])
    (readback :
      AssignmentReadback model type value) :
    ∃ block,
      locals identifier = some (block, type) ∧
      model.dereference type finalMemory block model.zeroOffset
        model.fullBitfield value := by
  cases entry with
  | intro allocatedMemory namesNodup allocation parameters temporaries =>
      rw [parameters_eq, arguments_eq] at parameters
      cases parameters with
      | cons memory headIdentifier headType tailParameters headValue
          tailValues block assignedMemory finalMemory lookup assign tail =>
          cases tail
          exact ⟨block, lookup, readback assign⟩

/--
After the singleton parameter has been bound, every generated
by-value local remains writable. This packages the allocation invariant and
its preservation across the exact one-element `bind_parameters` execution.
-/
theorem FunctionEntry1.singletonParameterByValueStoresAvailable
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
    (memoryLaws :
      FunctionEntry1MemoryLaws model allocator)
    {identifier : Clight.Ident}
    {type : Clight.CType}
    {value : model.Value}
    (parameters_eq :
      function.parameters = [(identifier, type)])
    (arguments_eq :
      arguments = [value])
    (typeByValue : ByValueType type) :
    ByValueLocalStoreAvailable model locals finalMemory := by
  cases entry with
  | intro allocatedMemory namesNodup allocation parameters temporaries =>
      have allocatedStores :
          ByValueLocalStoreAvailable model locals allocatedMemory :=
        memoryLaws.allocatedStoresAvailable allocation
      rw [parameters_eq, arguments_eq] at parameters
      cases parameters with
      | cons memory headIdentifier headType tailParameters headValue
          tailValues block assignedMemory finalMemory lookup assign tail =>
          cases tail
          apply memoryLaws.assignmentPreservesStoresAvailable
              (locals := locals)
              (memory := allocatedMemory)
              (memory' := finalMemory)
              (assignedType := type)
              (assignedBlock := block)
              (assignedOffset := model.zeroOffset)
              (assignedValue := value)
          · exact typeByValue
          · exact allocatedStores
          · simpa using assign

/--
The local-block distinctness result supplied by CompCert
`function_entry1`. The concrete Rocq audit derives this property from
`SimplLocalsproof.alloc_variables_injective`.
-/
def FunctionEntry1LocalBlocksInjective
    (model : Model)
    (allocator : LocalAllocator model) : Prop :=
  ∀ {function : Clight.Function}
    {arguments : List model.Value}
    {initialMemory finalMemory : model.Memory}
    {locals : LocalEnvironment model}
    {temps : TempEnvironment model},
    FunctionEntry1 model allocator function arguments initialMemory
      locals temps finalMemory →
    locals.BlocksInjective

/--
Every block valid before `function_entry1` is distinct from every automatic
local block freshly allocated during entry.

For the concrete CompCert model, `validBlock` is `Mem.valid_block`. The pinned
Rocq audit derives this law from `SimplLocalsproof.alloc_variables_range`.
-/
def FunctionEntry1PreexistingBlockDistinctFromLocals
    (model : Model)
    (allocator : LocalAllocator model) : Prop :=
  ∀ {function : Clight.Function}
    {arguments : List model.Value}
    {initialMemory finalMemory : model.Memory}
    {locals : LocalEnvironment model}
    {temps : TempEnvironment model}
    {existingBlock localBlock : model.Block}
    {identifier : Clight.Ident}
    {type : Clight.CType},
    FunctionEntry1 model allocator function arguments initialMemory
      locals temps finalMemory →
    model.validBlock initialMemory existingBlock →
    locals identifier = some (localBlock, type) →
    localBlock ≠ existingBlock

/--
The pointer-local assignment availability established by CompCert's
`function_entry1` for the exact singleton pointer parameter used by generated
boxed functions.

The pinned Rocq audit derives this from `alloc_variables`, the singleton
`bind_parameters` store, and CompCert's valid-access/store theorems.
-/
def FunctionEntry1PointerLocalStoresAvailable
    (model : Model)
    (allocator : LocalAllocator model) : Prop :=
  ∀ {function : Clight.Function}
    {arguments : List model.Value}
    {initialMemory finalMemory : model.Memory}
    {locals : LocalEnvironment model}
    {temps : TempEnvironment model}
    {argumentIdentifier : Clight.Ident}
    {argumentPointee : Clight.CType}
    {argumentAttributes : Clight.Attr}
    {argumentValue : model.Value},
    FunctionEntry1 model allocator function arguments initialMemory
      locals temps finalMemory →
    function.parameters =
      [(argumentIdentifier,
        .pointer argumentPointee argumentAttributes)] →
    arguments = [argumentValue] →
    PointerLocalStoreAvailable model locals finalMemory

/--
CompCert 3.18 `Clight.function_entry2`: after `SimplLocals`, only automatic
variables are memory locals and parameter values are installed as temporaries.
-/
inductive FunctionEntry2
    (model : Model)
    (allocator : LocalAllocator model)
    (function : Clight.Function)
    (arguments : List model.Value)
    (initialMemory : model.Memory)
    (locals : LocalEnvironment model)
    (temps : TempEnvironment model)
    (finalMemory : model.Memory) : Prop where
  | intro
      (variableNamesNodup :
        (function.variables.map Prod.fst).Nodup)
      (parameterNamesNodup :
        (function.parameters.map Prod.fst).Nodup)
      (parametersTempsDisjoint :
        ∀ identifier ∈ function.parameters.map Prod.fst,
          identifier ∉ function.temporaries.map Prod.fst)
      (allocation :
        AllocateVariables model allocator
          (emptyLocalEnvironment model) initialMemory
          function.variables locals finalMemory)
      (parameters :
        bindParameterTemps function.parameters arguments
            (createUndefinedTemps model function.temporaries) =
          some temps) :
      FunctionEntry2 model allocator function arguments initialMemory
        locals temps finalMemory

def functionEntry1
    (model : Model)
    (allocator : LocalAllocator model) :
    FunctionEntry model :=
  FunctionEntry1 model allocator

/-- The CompCert 3.18 Clight small-step transition shape. -/
inductive Step
    (model : Model)
    (functionEntry : FunctionEntry model) :
    State model → model.Trace → State model → Prop where
  | assign
      (hlvalue :
        EvalLValue model locals temps memory
          left block offset bitfield)
      (hrvalue :
        EvalExpr model locals temps memory right value)
      (hcast :
        model.cast value right.typeOf left.typeOf memory =
          some converted)
      (hassign :
        model.assign left.typeOf memory block offset bitfield
          converted memory') :
      Step model functionEntry
        (.executing function (.assign left right)
          continuation locals temps memory)
        model.emptyTrace
        (.executing function .skip
          continuation locals temps memory')
  | setTemp
      (heval :
        EvalExpr model locals temps memory expression value) :
      Step model functionEntry
        (.executing function
          (.setTemp identifier expression)
          continuation locals temps memory)
        model.emptyTrace
        (.executing function .skip continuation locals
          (temps.set identifier value) memory)
  | call
      (hclassify :
        model.classifyFunction functionExpression.typeOf =
          some (argumentTypes, resultType, convention))
      (hfunction :
        EvalExpr model locals temps memory
          functionExpression functionValue)
      (harguments :
        EvalExprList model locals temps memory
          arguments argumentTypes argumentValues)
      (hfind :
        model.findFunction functionValue = some calledFunction)
      (htype :
        fundefType calledFunction =
          Clight.CType.function argumentTypes resultType convention) :
      Step model functionEntry
        (.executing function
          (.call result functionExpression arguments)
          continuation locals temps memory)
        model.emptyTrace
        (.calling calledFunction argumentValues
          (.call result function locals temps continuation)
          memory)
  | builtin
      (harguments :
        EvalExprList model locals temps memory
          arguments argumentTypes argumentValues)
      (hexternal :
        model.externalCall external argumentValues memory
          trace resultValue memory') :
      Step model functionEntry
        (.executing function
          (.builtin result external argumentTypes arguments)
          continuation locals temps memory)
        trace
        (.executing function .skip continuation locals
          (setOptionalTemp result resultValue temps) memory')
  | sequence :
      Step model functionEntry
        (.executing function
          (.sequence first second)
          continuation locals temps memory)
        model.emptyTrace
        (.executing function first
          (.sequence second continuation)
          locals temps memory)
  | skipSequence :
      Step model functionEntry
        (.executing function .skip
          (.sequence statement continuation)
          locals temps memory)
        model.emptyTrace
        (.executing function statement
          continuation locals temps memory)
  | continueSequence :
      Step model functionEntry
        (.executing function .continue
          (.sequence statement continuation)
          locals temps memory)
        model.emptyTrace
        (.executing function .continue
          continuation locals temps memory)
  | breakSequence :
      Step model functionEntry
        (.executing function .break
          (.sequence statement continuation)
          locals temps memory)
        model.emptyTrace
        (.executing function .break
          continuation locals temps memory)
  | ifThenElse
      (heval :
        EvalExpr model locals temps memory condition value)
      (hbool :
        model.boolValue value condition.typeOf memory =
          some decision) :
      Step model functionEntry
        (.executing function
          (.ifThenElse condition thenBranch elseBranch)
          continuation locals temps memory)
        model.emptyTrace
        (.executing function
          (if decision then thenBranch else elseBranch)
          continuation locals temps memory)
  | loop :
      Step model functionEntry
        (.executing function (.loop body increment)
          continuation locals temps memory)
        model.emptyTrace
        (.executing function body
          (.loopBody body increment continuation)
          locals temps memory)
  | skipLoopBody :
      Step model functionEntry
        (.executing function .skip
          (.loopBody body increment continuation)
          locals temps memory)
        model.emptyTrace
        (.executing function increment
          (.loopIncrement body increment continuation)
          locals temps memory)
  | continueLoopBody :
      Step model functionEntry
        (.executing function .continue
          (.loopBody body increment continuation)
          locals temps memory)
        model.emptyTrace
        (.executing function increment
          (.loopIncrement body increment continuation)
          locals temps memory)
  | breakLoopBody :
      Step model functionEntry
        (.executing function .break
          (.loopBody body increment continuation)
          locals temps memory)
        model.emptyTrace
        (.executing function .skip
          continuation locals temps memory)
  | skipLoopIncrement :
      Step model functionEntry
        (.executing function .skip
          (.loopIncrement body increment continuation)
          locals temps memory)
        model.emptyTrace
        (.executing function (.loop body increment)
          continuation locals temps memory)
  | breakLoopIncrement :
      Step model functionEntry
        (.executing function .break
          (.loopIncrement body increment continuation)
          locals temps memory)
        model.emptyTrace
        (.executing function .skip
          continuation locals temps memory)
  | returnNone
      (hfree :
        model.freeLocals
          (model.blocksOfLocals locals) memory memory') :
      Step model functionEntry
        (.executing function (.return none)
          continuation locals temps memory)
        model.emptyTrace
        (.returning model.undefined
          continuation.callContinuation memory')
  | returnSome
      (heval :
        EvalExpr model locals temps memory expression value)
      (hcast :
        model.cast value expression.typeOf
            function.returnType memory =
          some converted)
      (hfree :
        model.freeLocals
          (model.blocksOfLocals locals) memory memory') :
      Step model functionEntry
        (.executing function (.return (some expression))
          continuation locals temps memory)
        model.emptyTrace
        (.returning converted
          continuation.callContinuation memory')
  | skipCall
      (hcall : continuation.IsCall)
      (hfree :
        model.freeLocals
          (model.blocksOfLocals locals) memory memory') :
      Step model functionEntry
        (.executing function .skip
          continuation locals temps memory)
        model.emptyTrace
        (.returning model.undefined continuation memory')
  | switch
      (heval :
        EvalExpr model locals temps memory
          discriminant value)
      (hargument :
        model.switchArgument value discriminant.typeOf =
          some argument) :
      Step model functionEntry
        (.executing function
          (.switch discriminant statements)
          continuation locals temps memory)
        model.emptyTrace
        (.executing function
          (sequenceOfLabeledStatements
            (selectSwitch argument statements))
          (.switch continuation)
          locals temps memory)
  | skipSwitch :
      Step model functionEntry
        (.executing function .skip
          (.switch continuation)
          locals temps memory)
        model.emptyTrace
        (.executing function .skip
          continuation locals temps memory)
  | breakSwitch :
      Step model functionEntry
        (.executing function .break
          (.switch continuation)
          locals temps memory)
        model.emptyTrace
        (.executing function .skip
          continuation locals temps memory)
  | continueSwitch :
      Step model functionEntry
        (.executing function .continue
          (.switch continuation)
          locals temps memory)
        model.emptyTrace
        (.executing function .continue
          continuation locals temps memory)
  | label :
      Step model functionEntry
        (.executing function (.label label body)
          continuation locals temps memory)
        model.emptyTrace
        (.executing function body
          continuation locals temps memory)
  | goto
      (hfind :
        findLabel label function.body
            continuation.callContinuation =
          some (statement, continuation')) :
      Step model functionEntry
        (.executing function (.goto label)
          continuation locals temps memory)
        model.emptyTrace
        (.executing function statement
          continuation' locals temps memory)
  | internalFunction
      (hentry :
        functionEntry function arguments memory
          locals temps memory') :
      Step model functionEntry
        (.calling (.internal function)
          arguments continuation memory)
        model.emptyTrace
        (.executing function function.body
          continuation locals temps memory')
  | externalFunction
      (hexternal :
        model.externalCall external arguments memory
          trace result memory') :
      Step model functionEntry
        (.calling
          (.external external argumentTypes resultType convention)
          arguments continuation memory)
        trace
        (.returning result continuation memory')
  | returnState :
      Step model functionEntry
        (.returning value
          (.call result function locals temps continuation)
          memory)
        model.emptyTrace
        (.executing function .skip continuation locals
          (setOptionalTemp result value temps) memory)

end LeanCodegen.CompCert.V318.ClightSemantics

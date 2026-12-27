/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.Locals
public import CertiLean.CompCert.V318.Semantics.Call

/-!
# Clight model laws discharged on the concrete model

`ClightSemantics.Model` leaves its scalar, memory and function-entry behavior to law
structures. This module proves them for `clightModel`: scalar assignment and casts,
function classification, function entry (allocation, writable locals, local blocks
distinct from existing memory, pointer stores after a boxed parameter binding),
global-environment resolution, and the pointer-memory laws.
-/

@[expose] public section

/-!
## Concrete scalar assignment laws for the generated-C simulation

This module packages cast canonicalization and scalar assignment readback as
the abstract law interface consumed by the exact IR-to-Clight simulation.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- Concrete pre-`SimplLocals` function-entry relation. -/
abbrev Clight1FunctionEntry
    (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    ClightSemantics.FunctionEntry (clightModel program runtime) :=
  ClightSemantics.FunctionEntry1
    (clightModel program runtime)
    (allocator program runtime)

/--
Successful concrete casts produce memory-independent canonical values, and
successful by-value assignments make those values readable at the assigned
location.
-/
theorem byValueAssignment
    (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    ClightSemantics.ByValueAssignmentLaws
      (clightModel program runtime) where
  castedAfterCast := by
    intro value converted sourceType targetType memory convertedEquation
    change
      Scalar.cast (Memory.scalarContext program.composites)
          value sourceType targetType memory =
        some converted at convertedEquation
    have canonical :
        Scalar.CanonicalFor targetType converted :=
      Scalar.canonical_of_cast
        (Memory.scalarContext program.composites)
        convertedEquation
    intro currentMemory
    change
      Scalar.cast (Memory.scalarContext program.composites)
          converted targetType targetType currentMemory =
        some converted
    exact
      Scalar.cast_canonical
        (Memory.scalarContext program.composites)
        canonical
  byValueReadbackAt := by
    intro type value byValue casted offset
    have sameCast :=
      casted Memory.empty
    change
      Scalar.cast (Memory.scalarContext program.composites)
          value type type Memory.empty =
        some value at sameCast
    have canonical :
        Scalar.CanonicalFor type value :=
      Scalar.canonical_of_cast
        (Memory.scalarContext program.composites)
        sameCast
    intro memory assignedMemory block assignment
    change
      Memory.assign program.composites type memory block offset
          .full value assignedMemory at assignment
    change
      Memory.dereference type assignedMemory block offset .full value
    cases byValue with
    | int size signedness attributes =>
        cases size <;> cases signedness <;>
          exact
            Memory.assign_readback_of_canonical
              rfl canonical assignment
    | long signedness attributes =>
        exact
          Memory.assign_readback_of_canonical
            rfl canonical assignment
    | float size attributes =>
        cases size <;>
          exact
            Memory.assign_readback_of_canonical
              rfl canonical assignment
    | pointer pointee attributes =>
        exact
          Memory.assign_readback_of_canonical
            rfl canonical assignment

end CertiLean.CompCert.V318.Concrete.Laws

/-!
## Concrete cast laws for the generated-C simulation

This module packages the executable CompCert 3.18 cast normalization theorem
as the abstract law interface consumed by the exact IR-to-Clight simulation.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/--
Every successful concrete cast is fixed by a repeated cast to its target type.
-/
theorem castIdempotence
    (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    ClightSemantics.CastIdempotenceLaws
      (clightModel program runtime) where
  castIdempotent := by
    intro value converted sourceType targetType memory convertedEquation
    exact
      Scalar.cast_idempotent
        (Memory.scalarContext program.composites)
        convertedEquation

end CertiLean.CompCert.V318.Concrete.Laws

/-!
## Concrete CompCert function classification

The concrete Clight model exposes function arguments, result type, and calling
convention by structural inspection of the function type.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- Structural function-type classification for the concrete Clight model. -/
theorem functionClassification
    (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    GeneratedMainSimulation.CompCertV318FunctionClassificationLaws
      (clightModel program runtime) where
  classifyFunctionType := by
    intro argumentTypes resultType convention
    rfl

end CertiLean.CompCert.V318.Concrete.Laws

/-!
## Concrete function-entry memory laws

This module packages total automatic-variable allocation, writable storage for
allocated scalar and array locals, and preservation of that storage across
generated-C assignments.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/--
The complete concrete memory package required by CompCert-shaped Clight
function entry.
-/
theorem functionEntry
    (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    ClightSemantics.FunctionEntry1MemoryLaws
      (clightModel program runtime)
      (allocator program runtime) where
  allocatorTotal := by
    intro memory size
    exact
      ⟨(memory.allocate 0 size).1,
        (memory.allocate 0 size).2,
        rfl⟩
  allocatedStoresAvailable := by
    intro finalLocals initialMemory finalMemory variables allocation
    exact
      Memory.allocateVariables_storesAvailable
        program runtime allocation
  assignmentPreservesStoresAvailable := by
    intro locals memory assignedMemory assignedType assignedBlock
      assignedOffset assignedValue assignedByValue available assignment
    change
      Memory.assign program.composites assignedType memory
          assignedBlock assignedOffset .full assignedValue
          assignedMemory at assignment
    exact
      Memory.assign_preserves_storesAvailable
        program runtime assignedByValue available assignment

/--
Bind any positionally matched list of by-value parameters after local
allocation. The returned store-availability invariant is ready for the next
parameter or for execution of the function body.
-/
theorem bindParameters_nonempty
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialMemory : Memory.State}
    {parameters : List (Clight.Ident × Clight.CType)}
    {values : List Value}
    (available :
      ClightSemantics.ByValueLocalStoreAvailable
        (clightModel program runtime) locals initialMemory)
    (parametersByValue :
      ∀ parameter ∈ parameters,
        ClightSemantics.ByValueType parameter.2)
    (lookup :
      ∀ {identifier : Clight.Ident} {type : Clight.CType},
        (identifier, type) ∈ parameters →
          ∃ block, locals identifier = some (block, type))
    (length_eq : parameters.length = values.length) :
    ∃ finalMemory,
      ClightSemantics.BindParameters
          (clightModel program runtime) locals initialMemory
          parameters values finalMemory ∧
        ClightSemantics.ByValueLocalStoreAvailable
          (clightModel program runtime) locals finalMemory := by
  induction parameters generalizing initialMemory values with
  | nil =>
      cases values with
      | nil =>
          exact
            ⟨initialMemory,
              ClightSemantics.BindParameters.nil
                (model := clightModel program runtime)
                (locals := locals) initialMemory,
              available⟩
      | cons value values =>
          simp at length_eq
  | cons parameter parameters inductionHypothesis =>
      obtain ⟨identifier, type⟩ := parameter
      cases values with
      | nil =>
          simp at length_eq
      | cons value values =>
          obtain ⟨block, localLookup⟩ :=
            lookup (identifier := identifier) (type := type) (by simp)
          obtain ⟨assignedMemory, assignment⟩ :=
            available.scalar
              (parametersByValue (identifier, type) (by simp))
              localLookup
          have assignedAvailable :
              ClightSemantics.ByValueLocalStoreAvailable
                (clightModel program runtime) locals assignedMemory :=
            (functionEntry program runtime).assignmentPreservesStoresAvailable
              (parametersByValue (identifier, type) (by simp))
              available assignment
          obtain ⟨finalMemory, tail, finalAvailable⟩ :=
            inductionHypothesis assignedAvailable
              (by
                intro candidate member
                exact parametersByValue candidate (by simp [member]))
              (by
                intro candidateIdentifier candidateType member
                exact lookup (by simp [member]))
              (by simpa using length_eq)
          exact
            ⟨finalMemory,
              .cons initialMemory identifier type parameters value values
                block assignedMemory finalMemory localLookup assignment tail,
              finalAvailable⟩

/--
Construct the exact concrete Clight1 function-entry relation for a
duplicate-free function whose incoming parameters are by-value and
positionally matched by the argument list.
-/
theorem functionEntry_nonempty
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (function : Clight.Function)
    (arguments : List Value)
    (initialMemory : Memory.State)
    (namesNodup :
      ((function.parameters ++ function.variables).map Prod.fst).Nodup)
    (parametersByValue :
      ∀ parameter ∈ function.parameters,
        ClightSemantics.ByValueType parameter.2)
    (length_eq :
      function.parameters.length = arguments.length) :
    ∃ locals temps finalMemory,
      ClightSemantics.FunctionEntry1
        (clightModel program runtime)
        (allocator program runtime)
        function arguments initialMemory locals temps finalMemory := by
  let laws := functionEntry program runtime
  obtain ⟨locals, allocatedMemory, allocation⟩ :=
    ClightSemantics.AllocateVariables.nonempty
      laws.allocatorTotal
      (ClightSemantics.emptyLocalEnvironment
        (clightModel program runtime))
      initialMemory
      (function.parameters ++ function.variables)
  have available :
      ClightSemantics.ByValueLocalStoreAvailable
        (clightModel program runtime) locals allocatedMemory :=
    laws.allocatedStoresAvailable allocation
  have lookup :
      ∀ {identifier : Clight.Ident} {type : Clight.CType},
        (identifier, type) ∈ function.parameters →
          ∃ block, locals identifier = some (block, type) := by
    intro identifier type member
    exact
      allocation.lookupOfMember namesNodup
        (List.mem_append_left function.variables member)
  obtain ⟨finalMemory, parameters, _finalAvailable⟩ :=
    bindParameters_nonempty program runtime available
      parametersByValue lookup length_eq
  let temps :=
    ClightSemantics.createUndefinedTemps
      (clightModel program runtime) function.temporaries
  exact
    ⟨locals, temps, finalMemory,
      .intro allocatedMemory namesNodup allocation parameters rfl⟩

end CertiLean.CompCert.V318.Concrete.Laws

/-!
## Concrete function-entry block laws

This module packages local-block injectivity and separation from preexisting
memory blocks for the exact concrete `function_entry1` relation.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- Concrete local-block injectivity after `function_entry1`. -/
theorem functionEntryLocalBlocksInjective
    (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    ClightSemantics.FunctionEntry1LocalBlocksInjective
      (clightModel program runtime)
      (allocator program runtime) := by
  intro function arguments initialMemory finalMemory locals temps entry
  cases entry with
  | intro allocatedMemory namesNodup allocation parameters temporaries =>
      exact
        Memory.allocateVariables_blocksInjective
          program runtime allocation

/--
Concrete separation of freshly allocated entry locals from every block valid
in the entry memory.
-/
theorem functionEntryPreexistingBlockDistinctFromLocals
    (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    ClightSemantics.FunctionEntry1PreexistingBlockDistinctFromLocals
      (clightModel program runtime)
      (allocator program runtime) := by
  intro function arguments initialMemory finalMemory locals temps
    existingBlock localBlock identifier type entry existingValid lookup
  cases entry with
  | intro allocatedMemory namesNodup allocation parameters temporaries =>
      exact
        Memory.allocateVariables_preexistingBlockDistinct
          program runtime allocation existingValid lookup

end CertiLean.CompCert.V318.Concrete.Laws

/-!
## Concrete function-entry pointer-store availability

This module derives writable pointer locals after the exact singleton pointer
parameter binding used by generated boxed functions.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/--
Every pointer local remains assignable after a singleton pointer parameter is
stored by concrete `function_entry1`.
-/
theorem functionEntryPointerLocalStoresAvailable
    (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    ClightSemantics.FunctionEntry1PointerLocalStoresAvailable
      (clightModel program runtime)
      (allocator program runtime) := by
  intro function arguments initialMemory finalMemory locals temps
    argumentIdentifier argumentPointee argumentAttributes argumentValue
    entry parametersEquation argumentsEquation
  have available :=
    entry.singletonParameterByValueStoresAvailable
      (functionEntry program runtime)
      parametersEquation argumentsEquation
      (.pointer argumentPointee argumentAttributes)
  intro identifier block pointee attributes value lookup
  exact
    available.scalar
      (.pointer pointee attributes) lookup

end CertiLean.CompCert.V318.Concrete.Laws

/-!
## Concrete generated-C global-environment laws

This module packages exact symbol, definition, function-pointer, and
global-variable resolution for uniquely named generated program definitions.
Function designators dereference by reference at offset zero in every memory.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

private def resolvedBlock
    (program : CheckedProgram)
    (identifier : Clight.Ident) :
    Block :=
  ((Global.ofProgram program.input).findSymbol identifier).getD .one

private theorem resolvedBlock_resolution
    (program : CheckedProgram)
    (namesNodup :
      (program.input.definitions.map Prod.fst).Nodup)
    (identifier : Clight.Ident)
    (definition : Clight.GlobDef)
    (member :
      (identifier, definition) ∈ program.input.definitions) :
    (Global.ofProgram program.input).findSymbol identifier =
        some (resolvedBlock program identifier) ∧
      (Global.ofProgram program.input).findDefinition
          (resolvedBlock program identifier) =
        some definition := by
  obtain ⟨block, symbol, definitionResolution⟩ :=
    Global.ofDefinitions_member_resolution
      program.input.publicNames
      program.input.definitions
      namesNodup
      identifier
      definition
      member
  have blockEq :
      resolvedBlock program identifier = block := by
    simp [resolvedBlock, Global.ofProgram, symbol]
  simpa [Global.ofProgram, blockEq] using
    And.intro symbol definitionResolution

/-- Resolve every generated global variable through the concrete environment. -/
@[no_expose] def globalVariableEnvironment
    (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    LeanObjectTagClight.ProgramGlobalVariableEnvironmentLaws
      (clightModel program runtime) program.input where
  variableDefinitionResolution := by
    intro namesNodup identifier globalDefinition member
    let resolution :=
      resolvedBlock_resolution program namesNodup identifier
        (.variable globalDefinition) member
    refine
      { block := resolvedBlock program identifier
        symbol := resolution.1
        variableInfo := ?_ }
    change
      (Global.ofProgram program.input).findVariableInfo
          (resolvedBlock program identifier) =
        some globalDefinition
    simp only [Global.Environment.findVariableInfo]
    rw [resolution.2]

/--
Resolve every generated function and its zero-offset designator through the
concrete environment, uniformly across memory states.
-/
@[no_expose] def globalEnvironmentAtEveryMemory
    (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
      (clightModel program runtime) program.input where
  atMemory := by
    intro memory
    constructor
    · intro namesNodup identifier function member
      let resolution :=
        resolvedBlock_resolution program namesNodup identifier
          (.function function) member
      refine
        { block := resolvedBlock program identifier
          symbol := resolution.1
          functionPointer := ?_ }
      change
        (Global.ofProgram program.input).findFunctionPointer
            (resolvedBlock program identifier) =
          some function
      simp only [Global.Environment.findFunctionPointer]
      rw [resolution.2]
    · intro function block
      cases function <;> rfl
    · intro block
      change
        (Global.ofProgram program.input).findFunction
            (.pointer block Offset.zero) =
          (Global.ofProgram program.input).findFunctionPointer block
      simp [Global.Environment.findFunction]

/-- The concrete global-environment laws specialized to one memory state. -/
def globalEnvironment
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : (clightModel program runtime).Memory) :
    LeanObjectTagClight.ProgramGlobalEnvironmentLaws
      (clightModel program runtime) program.input memory :=
  (globalEnvironmentAtEveryMemory program runtime).atMemory memory

end CertiLean.CompCert.V318.Concrete.Laws

/-!
## Concrete memory laws for the generated-C simulation

This module packages the executable memory locality theorems as the abstract
law interfaces consumed by the exact IR-to-Clight simulation.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/--
Concrete assignments preserve dereferences in every distinct memory block.
-/
theorem assignmentSeparation
    (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    ClightSemantics.AssignmentSeparation
      (clightModel program runtime) where
  preservesOtherDereference := by
    intro assignedType readType memory assignedMemory
      assignedBlock readBlock assignedOffset readOffset
      assignedBitfield readBitfield assignedValue readValue
      different assignment read
    exact
      Memory.assign_preserves_other_dereference
        different assignment read

end CertiLean.CompCert.V318.Concrete.Laws

/-!
## Concrete pointer-memory laws

This module packages pointer canonicality, assignment readback, dereference
separation, and preservation of pointer-local store availability for the
concrete CompCert 3.18 model.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- The complete pointer-specific memory package used by generated C. -/
theorem pointerMemory
    (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    ClightSemantics.PointerMemoryLaws
      (clightModel program runtime) where
  pointerCasted := by
    intro pointee attributes block offset memory
    change
      Scalar.cast (Memory.scalarContext program.composites)
          (.pointer block offset)
          (.pointer pointee attributes)
          (.pointer pointee attributes)
          memory =
        some (.pointer block offset)
    exact
      Scalar.cast_canonical
        (Memory.scalarContext program.composites)
        (by simp [Scalar.CanonicalFor])
  pointerAssignmentReadback := by
    intro pointee attributes block offset
    apply
      (byValueAssignment program runtime).byValueReadback
        (.pointer pointee attributes)
    intro memory
    change
      Scalar.cast (Memory.scalarContext program.composites)
          (.pointer block offset)
          (.pointer pointee attributes)
          (.pointer pointee attributes)
          memory =
        some (.pointer block offset)
    exact
      Scalar.cast_canonical
        (Memory.scalarContext program.composites)
        (by simp [Scalar.CanonicalFor])
  pointerAssignmentPreservesOtherPointer := by
    intro assignedPointee readPointee
      assignedAttribute readAttribute
      memory assignedMemory assignedBlock readBlock
      assignedOffset readOffset assignedValue readValue
      different assignment read
    exact
      (assignmentSeparation program runtime).preservesOtherDereference
        different assignment read
  pointerAssignmentPreservesLocalStoreAvailability := by
    intro locals memory assignedMemory assignedPointee assignedAttribute
      assignedBlock assignedOffset assignedValue available assignment
    intro identifier block pointee attributes value lookup
    have prior := available (value := value) lookup
    change
      Memory.assign program.composites
          (.pointer assignedPointee assignedAttribute)
          memory assignedBlock assignedOffset .full
          assignedValue assignedMemory at assignment
    change
      ∃ stored,
        Memory.assign program.composites
          (.pointer pointee attributes)
          assignedMemory block Offset.zero .full value stored
    exact
      Memory.assign_available_preserved
        (assignedAccess := rfl)
        (trackedAccess := rfl)
        assignment prior

end CertiLean.CompCert.V318.Concrete.Laws

/-!
## Function classification against `Concrete.classifyFunction`

The `classifyFunction` field of `clightModel` is `classifyFunctionType`, which reads off
`Concrete.classifyFunction`, the mirror of CompCert's `classify_fun`. The two agree on every
type: the field accepts the function types and the pointers to function types, with the case
that `classifyFunction` gives, and rejects exactly the types where `classifyFunction` gives
`.default`.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- The model's function classifier is `classifyFunction` (CompCert's `classify_fun`) on every
type: the function case as `some`, `.default` as `none`. -/
theorem clightModel_classifyFunction
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (type : Clight.CType) :
    (clightModel program runtime).classifyFunction type =
      match classifyFunction type with
      | .function arguments result convention =>
          some (arguments, result, convention)
      | .default => none :=
  rfl

/-- Where the model's classifier accepts a type, `classifyFunction` gives the same case, and
the type is that function type or a pointer to it. -/
theorem classifyFunction_of_clightModel
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {type result : Clight.CType}
    {arguments : List Clight.CType}
    {convention : Clight.CallingConvention}
    (accepted :
      (clightModel program runtime).classifyFunction type =
        some (arguments, result, convention)) :
    classifyFunction type = .function arguments result convention ∧
      (type = .function arguments result convention ∨
        ∃ attributes,
          type = .pointer (.function arguments result convention) attributes) := by
  rw [clightModel_classifyFunction] at accepted
  cases type with
  | function arguments' result' convention' =>
      cases accepted
      exact ⟨rfl, .inl rfl⟩
  | pointer element attributes =>
      cases element with
      | function arguments' result' convention' =>
          cases accepted
          exact ⟨rfl, .inr ⟨attributes, rfl⟩⟩
      | _ => cases accepted
  | _ => cases accepted

/-- Where the model's classifier rejects a type, `classifyFunction` gives `.default`. -/
theorem classifyFunction_of_clightModel_none
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {type : Clight.CType}
    (rejected : (clightModel program runtime).classifyFunction type = none) :
    classifyFunction type = .default := by
  rw [clightModel_classifyFunction] at rejected
  revert rejected
  cases classifyFunction type with
  | function => intro rejected; cases rejected
  | default => intro _; rfl

end CertiLean.CompCert.V318.Concrete.Laws

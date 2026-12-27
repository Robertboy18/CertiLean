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

module

public import CertiLean.CompCert.V318.Semantics.Model

import all CertiLean.CompCert.V318.Semantics.Model

/-!
# Clight local setup, evaluation and states

Function-entry building blocks and expression evaluation of CompCert 3.18's Clight over
an abstract `Model`. The module gives the exact recursive shapes of `alloc_variables`
(`AllocateVariables`) and `bind_parameters` (`BindParameters`) with their lookup,
absence, memory-invariant and dereference lemmas, the memory facts
`FunctionEntry1MemoryLaws` needed to build `function_entry1`, and the temporary
environments of `create_undef_temps` and `bind_parameter_temps`.

It then defines the mutual r-value and l-value judgments `EvalExpr` and `EvalLValue`,
with lemmas on constants, `sizeof`, binary operands, local and global variables,
and the memory independence of local addresses, followed by
left-to-right argument evaluation `EvalExprList`. Finally it covers switch-case
selection, continuations, the executing, calling and returning `State`s, `findLabel`
with its behavior on `sourceSeq` statement lists, and the `FunctionEntry` relation type.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.ClightSemantics

open CertiLean.CompCert.V318

/--
The exact recursive shape of CompCert 3.18 `Clight.alloc_variables`.
-/
inductive AllocateVariables
    (model : Model)
    (allocator : LocalAllocator model) :
    LocalEnvironment model → model.Memory →
      List (Clight.Ident × Clight.CType) →
      LocalEnvironment model → model.Memory → Prop where
  | nil
      (locals : LocalEnvironment model)
      (memory : model.Memory) :
      AllocateVariables model allocator locals memory [] locals memory
  | cons
      (locals : LocalEnvironment model)
      (memory : model.Memory)
      (identifier : Clight.Ident)
      (type : Clight.CType)
      (variables : List (Clight.Ident × Clight.CType))
      (allocatedMemory finalMemory : model.Memory)
      (block : model.Block)
      (finalLocals : LocalEnvironment model)
      (hallocate :
        allocator memory (model.sizeOf type) allocatedMemory block)
      (htail :
        AllocateVariables model allocator
          (locals.set identifier (block, type)) allocatedMemory
          variables finalLocals finalMemory) :
      AllocateVariables model allocator locals memory
        ((identifier, type) :: variables) finalLocals finalMemory

/--
Total local allocation recursively constructs the exact CompCert
`alloc_variables` relation for any finite declaration list.
-/
theorem AllocateVariables.nonempty
    {model : Model}
    {allocator : LocalAllocator model}
    (total : allocator.Total)
    (locals : LocalEnvironment model)
    (memory : model.Memory)
    (variables : List (Clight.Ident × Clight.CType)) :
    ∃ finalLocals finalMemory,
      AllocateVariables model allocator locals memory variables
        finalLocals finalMemory := by
  induction variables generalizing locals memory with
  | nil =>
      exact ⟨locals, memory, .nil locals memory⟩
  | cons entry variables inductionHypothesis =>
      obtain ⟨identifier, type⟩ := entry
      obtain ⟨allocatedMemory, block, allocation⟩ :=
        total memory (model.sizeOf type)
      obtain ⟨finalLocals, finalMemory, tail⟩ :=
        inductionHypothesis
          (locals := locals.set identifier (block, type))
          (memory := allocatedMemory)
      exact
        ⟨finalLocals, finalMemory,
          .cons locals memory identifier type variables
            allocatedMemory finalMemory block finalLocals
            allocation tail⟩

/--
The concrete memory facts required to construct CompCert
`function_entry1`: local allocation is total, allocated scalar locals and
representable automatic-array elements are writable, and one scalar store
preserves that complete writability invariant.
-/
structure FunctionEntry1MemoryLaws
    (model : Model)
    (allocator : LocalAllocator model) : Prop where
  allocatorTotal :
    allocator.Total
  allocatedStoresAvailable :
    ∀ {finalLocals : LocalEnvironment model}
      {initialMemory finalMemory : model.Memory}
      {variables : List (Clight.Ident × Clight.CType)},
      AllocateVariables model allocator
          (emptyLocalEnvironment model) initialMemory variables
          finalLocals finalMemory →
      ByValueLocalStoreAvailable model finalLocals finalMemory
  assignmentPreservesStoresAvailable :
    ByValueLocalStorePreservation model

/-- `set identifier binding` maps `identifier` to `binding`. -/
@[simp]
theorem LocalEnvironment.set_self
    {model : Model}
    (environment : LocalEnvironment model)
    (identifier : Clight.Ident)
    (binding : model.Block × Clight.CType) :
    environment.set identifier binding identifier = some binding := by
  simp [LocalEnvironment.set]

/-- `set identifier binding` leaves the lookup of every other identifier unchanged. -/
theorem LocalEnvironment.set_of_ne
    {model : Model}
    (environment : LocalEnvironment model)
    (identifier query : Clight.Ident)
    (binding : model.Block × Clight.CType)
    (hne : query ≠ identifier) :
    environment.set identifier binding query = environment query := by
  simp [LocalEnvironment.set, hne]

/--
Allocating variables whose names exclude a query preserves that query's lookup
in the local environment, whether it is a block and type or absent.
-/
theorem AllocateVariables.preservesLookup
    {model : Model}
    {allocator : LocalAllocator model}
    {initialLocals finalLocals : LocalEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {variables : List (Clight.Ident × Clight.CType)}
    (allocation :
      AllocateVariables model allocator initialLocals initialMemory
        variables finalLocals finalMemory)
    {query : Clight.Ident}
    {result : Option (model.Block × Clight.CType)}
    (hlookup :
      initialLocals query = result)
    (habsent :
      query ∉ variables.map Prod.fst) :
    finalLocals query = result := by
  induction allocation with
  | nil =>
      exact hlookup
  | cons locals memory identifier type variables allocatedMemory
      finalMemory block finalLocals hallocate htail
      inductionHypothesis =>
      simp only [List.map_cons, List.mem_cons, not_or] at habsent
      exact inductionHypothesis
        (LocalEnvironment.set_of_ne locals identifier query
          (block, type) habsent.1 |>.trans hlookup)
        habsent.2

/--
Every member of a duplicate-free allocation list resolves to a block carrying
its exact declared type in the final local environment.
-/
theorem AllocateVariables.lookupOfMember
    {model : Model}
    {allocator : LocalAllocator model}
    {initialLocals finalLocals : LocalEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {variables : List (Clight.Ident × Clight.CType)}
    (allocation :
      AllocateVariables model allocator initialLocals initialMemory
        variables finalLocals finalMemory)
    (namesNodup :
      (variables.map Prod.fst).Nodup)
    {identifier : Clight.Ident}
    {type : Clight.CType}
    (member :
      (identifier, type) ∈ variables) :
    ∃ block,
      finalLocals identifier = some (block, type) := by
  induction allocation with
  | nil =>
      simp at member
  | cons locals memory headIdentifier headType variables
      allocatedMemory finalMemory block finalLocals hallocate htail
      inductionHypothesis =>
      simp only [List.map_cons, List.nodup_cons] at namesNodup
      simp only [List.mem_cons] at member
      rcases member with member | member
      · cases member
        exact ⟨block,
          htail.preservesLookup
            (LocalEnvironment.set_self locals identifier
              (block, type))
            namesNodup.1⟩
      · exact inductionHypothesis namesNodup.2 member

/--
The exact recursive shape of CompCert 3.18 `Clight.bind_parameters`.
-/
inductive BindParameters
    (model : Model)
    (locals : LocalEnvironment model) :
    model.Memory →
      List (Clight.Ident × Clight.CType) →
      List model.Value → model.Memory → Prop where
  | nil
      (memory : model.Memory) :
      BindParameters model locals memory [] [] memory
  | cons
      (memory : model.Memory)
      (identifier : Clight.Ident)
      (type : Clight.CType)
      (parameters : List (Clight.Ident × Clight.CType))
      (value : model.Value)
      (values : List model.Value)
      (block : model.Block)
      (assignedMemory finalMemory : model.Memory)
      (hlookup :
        locals identifier = some (block, type))
      (hassign :
        model.assign type memory block model.zeroOffset
          model.fullBitfield value assignedMemory)
      (htail :
        BindParameters model locals assignedMemory
          parameters values finalMemory) :
      BindParameters model locals memory
        ((identifier, type) :: parameters)
        (value :: values) finalMemory

/--
Any memory invariant preserved by one parameter assignment, given the exact
local lookup that `bind_parameters` carries for that parameter, is preserved by
the complete recursive `bind_parameters` relation.
-/
theorem BindParameters.preservesMemoryInvariantWithLookup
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
        {identifier : Clight.Ident}
        {type : Clight.CType}
        {block : model.Block}
        {value : model.Value},
        locals identifier = some (block, type) →
        model.assign type memory block model.zeroOffset
            model.fullBitfield value assignedMemory →
        invariant memory →
        invariant assignedMemory)
    (initial : invariant initialMemory) :
    invariant finalMemory := by
  induction binding with
  | nil =>
      exact initial
  | cons memory identifier type parameters value values block
      assignedMemory finalMemory lookup assignment tail
      inductionHypothesis =>
      exact
        inductionHypothesis
          (preserved lookup assignment initial)

/--
One parameter declaration and its positionally corresponding incoming value.
-/
inductive ParameterValueMember
    {model : Model}
    (identifier : Clight.Ident)
    (type : Clight.CType)
    (value : model.Value) :
    List (Clight.Ident × Clight.CType) →
      List model.Value → Prop where
  | head
      (parameters : List (Clight.Ident × Clight.CType))
      (values : List model.Value) :
      ParameterValueMember identifier type value
        ((identifier, type) :: parameters) (value :: values)
  | tail
      (headIdentifier : Clight.Ident)
      (headType : Clight.CType)
      (headValue : model.Value)
      {parameters : List (Clight.Ident × Clight.CType)}
      {values : List model.Value}
      (member :
        ParameterValueMember identifier type value parameters values) :
      ParameterValueMember identifier type value
        ((headIdentifier, headType) :: parameters)
        (headValue :: values)

/--
Parameter stores to other allocated blocks preserve an existing local read.
-/
theorem BindParameters.preservesDereference
    {model : Model}
    {locals : LocalEnvironment model}
    {memory finalMemory : model.Memory}
    {parameters : List (Clight.Ident × Clight.CType)}
    {values : List model.Value}
    (binding :
      BindParameters model locals memory parameters values finalMemory)
    (separation : AssignmentSeparation model)
    (blocksInjective : locals.BlocksInjective)
    {identifier : Clight.Ident}
    {localType readType : Clight.CType}
    {block : model.Block}
    {readOffset : model.Offset}
    {readBitfield : model.Bitfield}
    {readValue : model.Value}
    (localLookup :
      locals identifier = some (block, localType))
    (identifierAbsent :
      identifier ∉ parameters.map Prod.fst)
    (initialDereference :
      model.dereference readType memory block readOffset
        readBitfield readValue) :
    model.dereference readType finalMemory block readOffset
      readBitfield readValue := by
  induction binding with
  | nil =>
      exact initialDereference
  | cons memory headIdentifier headType parameters headValue values
      headBlock assignedMemory finalMemory headLookup headAssign tail
      inductionHypothesis =>
      simp only [List.map_cons, List.mem_cons, not_or] at identifierAbsent
      have blocks_ne :
          headBlock ≠ block := by
        intro blocks_eq
        have identifiers_eq :
            headIdentifier = identifier :=
          blocksInjective headLookup localLookup blocks_eq
        exact identifierAbsent.1 identifiers_eq.symm
      exact inductionHypothesis
        identifierAbsent.2
        (separation.preservesOtherDereference blocks_ne headAssign
          initialDereference)

/--
Binding a duplicate-free parameter list leaves the selected incoming scalar
value readable from that parameter's exact local block.
-/
theorem BindParameters.dereferenceOfMember
    {model : Model}
    {locals : LocalEnvironment model}
    {memory finalMemory : model.Memory}
    {parameters : List (Clight.Ident × Clight.CType)}
    {values : List model.Value}
    (binding :
      BindParameters model locals memory parameters values finalMemory)
    (namesNodup :
      (parameters.map Prod.fst).Nodup)
    (separation : AssignmentSeparation model)
    (blocksInjective : locals.BlocksInjective)
    {identifier : Clight.Ident}
    {type : Clight.CType}
    {value : model.Value}
    (member :
      ParameterValueMember identifier type value parameters values)
    (readback :
      AssignmentReadback model type value) :
    ∃ block,
      locals identifier = some (block, type) ∧
      model.dereference type finalMemory block model.zeroOffset
        model.fullBitfield value := by
  induction binding with
  | nil =>
      cases member
  | cons memory headIdentifier headType parameters headValue values
      block assignedMemory finalMemory lookup assign tail
      inductionHypothesis =>
      simp only [List.map_cons, List.nodup_cons] at namesNodup
      cases member with
      | head =>
          exact
            ⟨block, lookup,
              tail.preservesDereference separation blocksInjective lookup
                namesNodup.1 (readback assign)⟩
      | tail _ _ _ member =>
          exact inductionHypothesis namesNodup.2 member

/--
CompCert 3.18 `Clight.create_undef_temps`.
-/
def createUndefinedTemps
    (model : Model) :
    List (Clight.Ident × Clight.CType) →
      TempEnvironment model
  | [] =>
      emptyTempEnvironment model
  | (identifier, _) :: temporaries =>
      (createUndefinedTemps model temporaries).set
        identifier model.undefined

/--
CompCert 3.18 `Clight.bind_parameter_temps`, used after `SimplLocals`.
-/
def bindParameterTemps
    {model : Model} :
    List (Clight.Ident × Clight.CType) →
      List model.Value → TempEnvironment model →
      Option (TempEnvironment model)
  | [], [], temporaries =>
      some temporaries
  | (identifier, _) :: parameters, value :: values, temporaries =>
      bindParameterTemps parameters values
        (temporaries.set identifier value)
  | _, _, _ =>
      none

/--
Set the temporary `identifier` to `value` when an identifier is given; with `none` the
environment is unchanged.
-/
def setOptionalTemp
    {model : Model}
    (identifier : Option Clight.Ident)
    (value : model.Value)
    (environment : TempEnvironment model) :
    TempEnvironment model :=
  match identifier with
  | none => environment
  | some identifier => environment.set identifier value

/--
The C function type of an internal function: its parameter types, return type and calling
convention.
-/
def functionType (function : Clight.Function) :
    Clight.CType :=
  .function
    (function.parameters.map Prod.snd)
    function.returnType
    function.callingConvention

/-- The C function type of a function definition, internal or external. -/
def fundefType : Clight.Fundef → Clight.CType
  | .internal function =>
      functionType function
  | .external _ arguments result convention =>
      .function arguments result convention

mutual

  /-- CompCert's Clight r-value expression judgment. -/
  inductive EvalExpr
      (model : Model)
      (locals : LocalEnvironment model)
      (temps : TempEnvironment model)
      (memory : model.Memory) :
      Clight.Expr → model.Value → Prop where
    | constInt :
        EvalExpr model locals temps memory
          (.constInt bits type) (model.intValue bits)
    | constFloat :
        EvalExpr model locals temps memory
          (.constFloat bits type) (model.floatValue bits)
    | constSingle :
        EvalExpr model locals temps memory
          (.constSingle bits type) (model.singleValue bits)
    | constLong :
        EvalExpr model locals temps memory
          (.constLong bits type) (model.longValue bits)
    | temp
        (hlookup : temps identifier = some value) :
        EvalExpr model locals temps memory
          (.tempVariable identifier type) value
    | addressOf
        (hlvalue :
          EvalLValue model locals temps memory
            expression block offset model.fullBitfield) :
        EvalExpr model locals temps memory
          (.addressOf expression type)
          (model.pointerValue block offset)
    | unary
        (hvalue :
          EvalExpr model locals temps memory expression value)
        (hoperation :
          model.unary operation value expression.typeOf memory =
            some result) :
        EvalExpr model locals temps memory
          (.unary operation expression type) result
    | binary
        (hleft :
          EvalExpr model locals temps memory left leftValue)
        (hright :
          EvalExpr model locals temps memory right rightValue)
        (hoperation :
          model.binary operation
              leftValue left.typeOf rightValue right.typeOf memory =
            some result) :
        EvalExpr model locals temps memory
          (.binary operation left right type) result
    | cast
        (hvalue :
          EvalExpr model locals temps memory expression value)
        (hcast :
          model.cast value expression.typeOf type memory =
            some result) :
        EvalExpr model locals temps memory
          (.cast expression type) result
    | sizeOf :
        EvalExpr model locals temps memory
          (.sizeOf measured type)
          (model.sizeValue (model.sizeOf measured))
    | alignOf :
        EvalExpr model locals temps memory
          (.alignOf measured type)
          (model.alignValue (model.alignOf measured))
    | lvalue
        (hlvalue :
          EvalLValue model locals temps memory
            expression block offset bitfield)
        (hdereference :
          model.dereference expression.typeOf memory
            block offset bitfield value) :
        EvalExpr model locals temps memory expression value

  /-- CompCert's Clight l-value expression judgment. -/
  inductive EvalLValue
      (model : Model)
      (locals : LocalEnvironment model)
      (temps : TempEnvironment model)
      (memory : model.Memory) :
      Clight.Expr → model.Block → model.Offset →
        model.Bitfield → Prop where
    | local
        (hlookup :
          locals identifier = some (block, type)) :
        EvalLValue model locals temps memory
          (.variable identifier type)
          block model.zeroOffset model.fullBitfield
    | global
        (hlocal : locals identifier = none)
        (hglobal : model.findSymbol identifier = some block) :
        EvalLValue model locals temps memory
          (.variable identifier type)
          block model.zeroOffset model.fullBitfield
    | dereference
        (hpointer :
          EvalExpr model locals temps memory expression
            (model.pointerValue block offset)) :
        EvalLValue model locals temps memory
          (.dereference expression type)
          block offset model.fullBitfield
    | structField
        (hpointer :
          EvalExpr model locals temps memory expression
            (model.pointerValue block offset))
        (htype : expression.typeOf = .struct composite attributes)
        (hfield :
          model.structFieldOffset composite field =
            some (delta, bitfield)) :
        EvalLValue model locals temps memory
          (.field expression field type)
          block (model.addOffset offset delta) bitfield
    | unionField
        (hpointer :
          EvalExpr model locals temps memory expression
            (model.pointerValue block offset))
        (htype : expression.typeOf = .union composite attributes)
        (hfield :
          model.unionFieldOffset composite field =
            some (delta, bitfield)) :
        EvalLValue model locals temps memory
          (.field expression field type)
          block (model.addOffset offset delta) bitfield

end

/-- Evaluation of an integer constant determines its result value. -/
theorem EvalExpr.constInt_value
    {model : Model}
    {locals : LocalEnvironment model}
    {temps : TempEnvironment model}
    {memory : model.Memory}
    {bits : UInt32}
    {type : Clight.CType}
    {result : model.Value}
    (evaluation :
      EvalExpr model locals temps memory (.constInt bits type) result) :
    result = model.intValue bits := by
  generalize expression_eq :
      (.constInt bits type : Clight.Expr) = expression at evaluation
  cases evaluation <;> cases expression_eq
  case constInt =>
    rfl
  case lvalue lvalue _ =>
    cases lvalue

/-- Evaluation of a long constant determines its result value. -/
theorem EvalExpr.constLong_value
    {model : Model}
    {locals : LocalEnvironment model}
    {temps : TempEnvironment model}
    {memory : model.Memory}
    {bits : UInt64}
    {type : Clight.CType}
    {result : model.Value}
    (evaluation :
      EvalExpr model locals temps memory (.constLong bits type) result) :
    result = model.longValue bits := by
  generalize expression_eq :
      (.constLong bits type : Clight.Expr) = expression at evaluation
  cases evaluation <;> cases expression_eq
  case constLong =>
    rfl
  case lvalue lvalue _ =>
    cases lvalue

/-- Evaluation of `sizeof` determines its result value. -/
theorem EvalExpr.sizeOf_value
    {model : Model}
    {locals : LocalEnvironment model}
    {temps : TempEnvironment model}
    {memory : model.Memory}
    {measured type : Clight.CType}
    {result : model.Value}
    (evaluation :
      EvalExpr model locals temps memory (.sizeOf measured type) result) :
    result = model.sizeValue (model.sizeOf measured) := by
  generalize expression_eq :
      (.sizeOf measured type : Clight.Expr) = expression at evaluation
  cases evaluation <;> cases expression_eq
  case sizeOf =>
    rfl
  case lvalue lvalue _ =>
    cases lvalue

/--
Evaluation of a binary expression exposes the two operand evaluations and the
deterministic operation equation.
-/
theorem EvalExpr.binary_components
    {model : Model}
    {locals : LocalEnvironment model}
    {temps : TempEnvironment model}
    {memory : model.Memory}
    {left right : Clight.Expr}
    {operation : Clight.BinaryOperation}
    {type : Clight.CType}
    {result : model.Value}
    (evaluation :
      EvalExpr model locals temps memory
        (.binary operation left right type) result) :
    ∃ leftValue rightValue,
      EvalExpr model locals temps memory left leftValue ∧
        EvalExpr model locals temps memory right rightValue ∧
        model.binary operation
            leftValue left.typeOf rightValue right.typeOf memory =
          some result := by
  generalize expression_eq :
      (.binary operation left right type : Clight.Expr) =
        expression at evaluation
  cases evaluation <;> cases expression_eq
  case binary leftEvaluation rightEvaluation operationEvaluation =>
    exact
      ⟨_, _, leftEvaluation, rightEvaluation, operationEvaluation⟩
  case lvalue lvalue _ =>
    cases lvalue

/--
An l-value evaluation of a variable with a known local binding denotes that
binding's block at the standard scalar-local location.
-/
theorem EvalLValue.variable_location_of_local
    {model : Model}
    {locals : LocalEnvironment model}
    {temps : TempEnvironment model}
    {memory : model.Memory}
    {identifier : Clight.Ident}
    {type : Clight.CType}
    {block expectedBlock : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield}
    (evaluate :
      EvalLValue model locals temps memory
        (.variable identifier type) block offset bitfield)
    (lookup :
      locals identifier = some (expectedBlock, type)) :
    block = expectedBlock ∧
      offset = model.zeroOffset ∧
      bitfield = model.fullBitfield := by
  cases evaluate with
  | «local» actualLookup =>
      have pair_eq :
          (block, type) = (expectedBlock, type) :=
        Option.some.inj (actualLookup.symm.trans lookup)
      exact ⟨congrArg Prod.fst pair_eq, rfl, rfl⟩
  | global localAbsent _ =>
      rw [lookup] at localAbsent
      cases localAbsent

/--
Evaluation of the address of a nonlocal variable with a known global symbol
produces that symbol's block at offset zero.
-/
theorem EvalExpr.addressOf_variable_value_of_global
    {model : Model}
    {locals : LocalEnvironment model}
    {temps : TempEnvironment model}
    {memory : model.Memory}
    {identifier : Clight.Ident}
    {variableType pointerType : Clight.CType}
    {value : model.Value}
    {expectedBlock : model.Block}
    (evaluation :
      EvalExpr model locals temps memory
        (.addressOf (.variable identifier variableType) pointerType)
        value)
    (localAbsent :
      locals identifier = none)
    (symbol :
      model.findSymbol identifier = some expectedBlock) :
    value =
      model.pointerValue expectedBlock model.zeroOffset := by
  generalize expression_eq :
      (.addressOf (.variable identifier variableType) pointerType :
        Clight.Expr) = expression at evaluation
  cases evaluation <;> cases expression_eq
  case addressOf lvalue =>
    cases lvalue with
    | «local» lookup =>
        rw [localAbsent] at lookup
        contradiction
    | global _ actualSymbol =>
        rw [symbol] at actualSymbol
        cases actualSymbol
        rfl
  case lvalue lvalue _ =>
    cases lvalue

/--
Reading a local variable exposes the dereference of the block selected by the
local environment.
-/
theorem EvalExpr.local_variable_dereference
    {model : Model}
    {locals : LocalEnvironment model}
    {temps : TempEnvironment model}
    {memory : model.Memory}
    {identifier : Clight.Ident}
    {type : Clight.CType}
    {block : model.Block}
    {value : model.Value}
    (lookup :
      locals identifier = some (block, type))
    (evaluation :
      EvalExpr model locals temps memory
        (.variable identifier type) value) :
    model.dereference type memory block model.zeroOffset
      model.fullBitfield value := by
  cases evaluation with
  | lvalue lvalue dereference =>
      cases lvalue <;> simp_all
      change
        model.dereference type memory block model.zeroOffset
          model.fullBitfield value at dereference
      exact dereference

/--
An assignment to one local block preserves evaluation of a distinct local
variable.
-/
theorem EvalExpr.local_variable_preserved_by_assignment
    {model : Model}
    (separation : AssignmentSeparation model)
    {locals : LocalEnvironment model}
    {temps : TempEnvironment model}
    {memory memory' : model.Memory}
    {assignedIdentifier readIdentifier : Clight.Ident}
    {assignedLocalType readType assignedType : Clight.CType}
    {assignedBlock readBlock : model.Block}
    {assignedOffset : model.Offset}
    {assignedBitfield : model.Bitfield}
    {assignedValue readValue : model.Value}
    (blocksInjective : locals.BlocksInjective)
    (assignedLookup :
      locals assignedIdentifier =
        some (assignedBlock, assignedLocalType))
    (readLookup :
      locals readIdentifier = some (readBlock, readType))
    (identifiersDistinct :
      assignedIdentifier ≠ readIdentifier)
    (assignment :
      model.assign assignedType memory assignedBlock assignedOffset
        assignedBitfield assignedValue memory')
    (readEvaluation :
      EvalExpr model locals temps memory
        (.variable readIdentifier readType) readValue) :
    EvalExpr model locals temps memory'
      (.variable readIdentifier readType) readValue := by
  have blocksDistinct : assignedBlock ≠ readBlock := by
    intro blocksEqual
    exact identifiersDistinct
      (blocksInjective assignedLookup readLookup blocksEqual)
  exact .lvalue
    (.local readLookup)
    (separation.preservesOtherDereference blocksDistinct assignment
      (local_variable_dereference readLookup readEvaluation))

/--
Taking the address of a local variable is independent of memory. The existing
evaluation fixes the result value, while the local-environment lookup
reconstructs the same address in the new memory.
-/
theorem EvalExpr.address_of_local_memory_irrelevant
    {model : Model}
    {locals : LocalEnvironment model}
    {temps temps' : TempEnvironment model}
    {memory memory' : model.Memory}
    {identifier : Clight.Ident}
    {type pointerType : Clight.CType}
    {block : model.Block}
    {value : model.Value}
    (lookup :
      locals identifier = some (block, type))
    (evaluation :
      EvalExpr model locals temps memory
        (.addressOf (.variable identifier type) pointerType) value) :
    EvalExpr model locals temps' memory'
      (.addressOf (.variable identifier type) pointerType) value := by
  cases evaluation with
  | addressOf lvalue =>
      cases lvalue <;> simp_all
      exact .addressOf (.local (by assumption))
  | lvalue lvalue dereference =>
      cases lvalue <;> simp_all

/-- Left-to-right call-argument evaluation and conversion. -/
inductive EvalExprList
    (model : Model)
    (locals : LocalEnvironment model)
    (temps : TempEnvironment model)
    (memory : model.Memory) :
    List Clight.Expr → List Clight.CType →
      List model.Value → Prop where
  | nil :
      EvalExprList model locals temps memory [] [] []
  | cons
      (heval :
        EvalExpr model locals temps memory expression value)
      (hcast :
        model.cast value expression.typeOf formalType memory =
          some converted)
      (htail :
        EvalExprList model locals temps memory
          expressions formalTypes values) :
      EvalExprList model locals temps memory
        (expression :: expressions)
        (formalType :: formalTypes)
        (converted :: values)

/-- A temporary as the sole argument of a call: its value, cast to the type it already has. -/
theorem EvalExprList.singletonTemp
    {model : Model}
    {locals : LocalEnvironment model}
    {temps : TempEnvironment model}
    {memory : model.Memory}
    {identifier : Clight.Ident}
    {type : Clight.CType}
    {value : model.Value}
    (parameter : temps identifier = some value)
    (argumentCast : model.cast value type type memory = some value) :
    EvalExprList model locals temps memory
      [.tempVariable identifier type] [type] [value] :=
  .cons (.temp parameter) argumentCast .nil

/--
The suffix of a switch body that starts at its first `default` case, or `nil` if it has none.
-/
def selectSwitchDefault :
    Clight.LabeledStatements → Clight.LabeledStatements
  | .nil =>
      .nil
  | statements@(.cons none _ _) =>
      statements
  | .cons (some _) _ tail =>
      selectSwitchDefault tail

/--
The suffix of a switch body that starts at the first `case value`, or `none` if no case
carries `value`.
-/
def selectSwitchCase
    (value : Int) :
    Clight.LabeledStatements → Option Clight.LabeledStatements
  | .nil =>
      none
  | .cons none _ tail =>
      selectSwitchCase value tail
  | statements@(.cons (some candidate) _ tail) =>
      if candidate = value then some statements
      else selectSwitchCase value tail

/--
The suffix of a switch body selected by `value`: from the first `case value` if there is one,
otherwise from the first `default` case, and `nil` if there is neither.
-/
def selectSwitch
    (value : Int)
    (statements : Clight.LabeledStatements) :
    Clight.LabeledStatements :=
  match selectSwitchCase value statements with
  | some selected => selected
  | none => selectSwitchDefault statements

/--
The bodies of a switch body in order, without their case labels, as a right-nested
`sequence` ending in `skip`.
-/
def sequenceOfLabeledStatements :
    Clight.LabeledStatements → Clight.Statement
  | .nil =>
      .skip
  | .cons _ statement tail =>
      .sequence statement (sequenceOfLabeledStatements tail)

/--
Clight continuations: `stop` is empty, `sequence` runs a statement next, `loopBody` and
`loopIncrement` are inside the body or increment of a loop, `switch` is inside a switch, and
`call` returns to a caller with its function, locals and temporaries.
-/
inductive Continuation (model : Model) where
  | stop
  | sequence
      (next : Clight.Statement)
      (continuation : Continuation model)
  | loopBody
      (body increment : Clight.Statement)
      (continuation : Continuation model)
  | loopIncrement
      (body increment : Clight.Statement)
      (continuation : Continuation model)
  | switch
      (continuation : Continuation model)
  | call
      (result : Option Clight.Ident)
      (function : Clight.Function)
      (locals : LocalEnvironment model)
      (temps : TempEnvironment model)
      (continuation : Continuation model)

/--
Drop the `sequence`, loop and `switch` frames of a continuation, down to the nearest
`call` or `stop`.
-/
def Continuation.callContinuation
    {model : Model} :
    Continuation model → Continuation model
  | .sequence _ continuation
  | .loopBody _ _ continuation
  | .loopIncrement _ _ continuation
  | .switch continuation =>
      continuation.callContinuation
  | continuation =>
      continuation

/-- A continuation is a call continuation when it is `stop` or `call`. -/
def Continuation.IsCall
    {model : Model} :
    Continuation model → Prop
  | .stop
  | .call .. =>
      True
  | _ =>
      False

/--
Clight states: executing a statement of a function with its continuation, locals, temporaries
and memory; calling a function definition on argument values; returning a value to a
continuation.
-/
inductive State (model : Model) where
  | executing
      (function : Clight.Function)
      (statement : Clight.Statement)
      (continuation : Continuation model)
      (locals : LocalEnvironment model)
      (temps : TempEnvironment model)
      (memory : model.Memory)
  | calling
      (function : Clight.Fundef)
      (arguments : List model.Value)
      (continuation : Continuation model)
      (memory : model.Memory)
  | returning
      (value : model.Value)
      (continuation : Continuation model)
      (memory : model.Memory)

mutual

  /--
  Search `statement` for the label `label`, first match in source order. On success return the
  body of the labeled statement and the continuation it runs in, built from `continuation` and
  the enclosing sequences, loops and switches.
  -/
  def findLabel
      {model : Model}
      (label : Clight.Ident)
      (statement : Clight.Statement)
      (continuation : Continuation model) :
      Option (Clight.Statement × Continuation model) :=
    match statement with
    | .sequence first second =>
        match
            findLabel label first
              (.sequence second continuation) with
        | some result => some result
        | none => findLabel label second continuation
    | .ifThenElse _ thenBranch elseBranch =>
        match findLabel label thenBranch continuation with
        | some result => some result
        | none => findLabel label elseBranch continuation
    | .loop body increment =>
        match
            findLabel label body
              (.loopBody body increment continuation) with
        | some result => some result
        | none =>
            findLabel label increment
              (.loopIncrement body increment continuation)
    | .switch _ statements =>
        findLabelInLabeled label statements
          (.switch continuation)
    | .label candidate body =>
        if candidate = label then some (body, continuation)
        else findLabel label body continuation
    | _ =>
        none

  /--
  Search the cases of a switch body in order for `label`. A body found inside a case runs
  with the bodies of the later cases sequenced before `continuation`.
  -/
  def findLabelInLabeled
      {model : Model}
      (label : Clight.Ident)
      (statements : Clight.LabeledStatements)
      (continuation : Continuation model) :
      Option (Clight.Statement × Continuation model) :=
    match statements with
    | .nil =>
        none
    | .cons _ statement tail =>
        match
            findLabel label statement
              (.sequence
                (sequenceOfLabeledStatements tail)
                continuation) with
        | some result => some result
        | none =>
            findLabelInLabeled label tail continuation

end

/--
Continuation installed after entering a label whose statement-list suffix was
assembled with `Clight.Statement.sourceSeq`.
-/
def Continuation.afterSourceSeq
    {model : Model}
    (statements : List Clight.Statement)
    (continuation : Continuation model) :
    Continuation model :=
  match Clight.Statement.sourceSeq statements with
  | .skip => continuation
  | statement => .sequence statement continuation

/--
The first statement of a source sequence is its own label target. The
resulting continuation executes the exact remaining source-sequence suffix.
-/
theorem findLabel_sourceSeq_label_head
    {model : Model}
    (label : Clight.Ident)
    (body : Clight.Statement)
    (suffix : List Clight.Statement)
    (continuation : Continuation model) :
    findLabel label
        (Clight.Statement.sourceSeq
          (Clight.Statement.label label body :: suffix))
        continuation =
      some
        (body,
          Continuation.afterSourceSeq suffix continuation) := by
  rw [Clight.Statement.sourceSeq]
  generalize hsequence :
      Clight.Statement.sourceSeq suffix = sequence
  cases sequence <;>
    simp [Clight.Statement.sourceSequence, findLabel,
      Continuation.afterSourceSeq, hsequence]

/--
An absent left statement does not affect a successful lookup in the right
statement of a source sequence.
-/
theorem findLabel_sourceSequence_of_left_absent
    {model : Model}
    {label : Clight.Ident}
    {left right body : Clight.Statement}
    {continuation bodyContinuation : Continuation model}
    (hleft :
      ∀ (nextContinuation : Continuation model),
        findLabel label left nextContinuation = none)
    (hright :
      findLabel label right continuation =
        some (body, bodyContinuation))
    (hrightNonempty :
      right ≠ .skip) :
    findLabel label
        (Clight.Statement.sourceSequence left right)
        continuation =
      some (body, bodyContinuation) := by
  cases left <;> cases right <;>
    simp_all [Clight.Statement.sourceSequence, findLabel]

/--
Locate a label at an arbitrary position in a source statement list. Statements
before the selected label must have no matching nested label; the theorem
computes the continuation from the exact suffix after the selected label.
-/
theorem findLabel_sourceSeq_insert
    {model : Model}
    (label : Clight.Ident)
    (body : Clight.Statement)
    (before after : List Clight.Statement)
    (continuation : Continuation model)
    (hprefix :
      ∀ statement ∈ before,
        ∀ (nextContinuation : Continuation model),
          findLabel label statement nextContinuation = none) :
    findLabel label
        (Clight.Statement.sourceSeq
          (before ++
            Clight.Statement.label label body :: after))
        continuation =
      some
        (body,
          Continuation.afterSourceSeq after continuation) := by
  induction before with
  | nil =>
      exact findLabel_sourceSeq_label_head
        label body after continuation
  | cons statement before inductionHypothesis =>
      rw [List.cons_append, Clight.Statement.sourceSeq]
      apply findLabel_sourceSequence_of_left_absent
      · exact hprefix statement (by simp)
      · apply inductionHypothesis
        intro candidate hcandidate
        exact hprefix candidate (by simp [hcandidate])
      · intro hequality
        have hlookup :=
          inductionHypothesis (by
            intro candidate hcandidate
            exact hprefix candidate (by simp [hcandidate]))
        rw [hequality] at hlookup
        simp [findLabel] at hlookup

/--
Locate a label inside an arbitrary selected statement of a source statement
list. The selected statement receives the continuation for the exact suffix
that follows it.
-/
theorem findLabel_sourceSeq_insert_statement
    {model : Model}
    {label : Clight.Ident}
    {selected body : Clight.Statement}
    {bodyContinuation : Continuation model}
    (before after : List Clight.Statement)
    (continuation : Continuation model)
    (hprefix :
      ∀ statement ∈ before,
        ∀ (nextContinuation : Continuation model),
          findLabel label statement nextContinuation = none)
    (hselected :
      findLabel label selected
          (Continuation.afterSourceSeq after continuation) =
        some (body, bodyContinuation)) :
    findLabel label
        (Clight.Statement.sourceSeq
          (before ++ selected :: after))
        continuation =
      some (body, bodyContinuation) := by
  induction before with
  | nil =>
      rw [List.nil_append, Clight.Statement.sourceSeq]
      generalize hsuffix :
          Clight.Statement.sourceSeq after = suffix at hselected ⊢
      cases selected <;> cases suffix <;>
        simp_all [Clight.Statement.sourceSequence,
          Continuation.afterSourceSeq, findLabel]
  | cons statement before inductionHypothesis =>
      rw [List.cons_append, Clight.Statement.sourceSeq]
      apply findLabel_sourceSequence_of_left_absent
      · exact hprefix statement (by simp)
      · apply inductionHypothesis
        intro candidate hcandidate
        exact hprefix candidate (by simp [hcandidate])
      · intro hequality
        have hlookup :=
          inductionHypothesis
            (by
              intro candidate hcandidate
              exact hprefix candidate (by simp [hcandidate]))
        rw [hequality] at hlookup
        simp [findLabel] at hlookup

/--
The type of a function-entry relation: for a function, argument values and memory, it gives
the local environment, temporaries and memory at which the body starts.
-/
abbrev FunctionEntry (model : Model) :=
  Clight.Function → List model.Value → model.Memory →
    LocalEnvironment model → TempEnvironment model →
    model.Memory → Prop

end CertiLean.CompCert.V318.ClightSemantics

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions) and
the `eq_def` lemmas below. -/
attribute [local simp] CertiLean.CompCert.V318.ClightSemantics.findLabelInLabeled
  CertiLean.CompCert.V318.ClightSemantics.findLabelInLabeled.eq_def
  CertiLean.CompCert.V318.ClightSemantics.selectSwitchCase
  CertiLean.CompCert.V318.ClightSemantics.selectSwitchCase.eq_def
  CertiLean.CompCert.V318.ClightSemantics.selectSwitchDefault
  CertiLean.CompCert.V318.ClightSemantics.selectSwitchDefault.eq_def
  CertiLean.CompCert.V318.ClightSemantics.sequenceOfLabeledStatements
  CertiLean.CompCert.V318.ClightSemantics.sequenceOfLabeledStatements.eq_def
  CertiLean.CompCert.V318.ClightSemantics.setOptionalTemp

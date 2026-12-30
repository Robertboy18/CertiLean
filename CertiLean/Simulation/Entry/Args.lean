/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Entry.Laws

import all CertiLean.Simulation.Block.Locals

/-!
# Resources for the boxed-argument prefix

Function entry of boxed declarations, which receive their arguments through the single
parameter `_args` and unpack them into locals by a prefix of declarations.
`GeneratedBoxedArgumentExecutionResources` lists, entry by entry, the CompCert resources
that execute this prefix. `GeneratedBoxedArgumentStoreResources` keeps only the memory
operations, `GeneratedBoxedArgumentDestinationLocals` connects each destination to its
function-entry local, and `GeneratedBoxedArgumentMemoryResources` is the memory side of
the prefix.

The theorems build these resources from progressively weaker inputs: destination locals
from the membership certificate of the lowering, store resources from initialized
arguments and writable pointer locals, memory resources from one `_args` certificate,
from its pointer-law form, from the singleton function entry or from CompCert's
`function_entry1`, and then the execution resources. The last theorems derive them from
a successful `emitFunctionDefinition` result, whose store lowering of the prefix into
`_args` is `BoxedEntryEmission.storeLowering`.
-/

@[expose] public section

namespace CertiLean.EmitC.RuntimeRefinement

open CertiLean.CompCert.V318

open CertiLean.EmitC

/--
Entry-by-entry CompCert resources for executing the
boxed-argument declaration prefix. The indices retain the exact emitted
Surface statements, checked Clight statements, lowering states, and memory
thread at arbitrary parameter arity.
-/
inductive GeneratedBoxedArgumentExecutionResources
    (directContext : Direct.Context)
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    {bindingLoweringState : ToClight.State}
    (generatedLocal :
      SemanticBridge.GeneratedLocalBindingCertificate clightContext
        bindingLoweringState (.pointer .leanObjectPointer) "_args")
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (arrayBlock : model.Block)
    (arrayOffset : model.Offset)
    (clightSuffix : List Clight.Statement) :
    List (Lean.Compiler.LCNF.Param .impure × Nat) →
    List Surface.Statement →
    ToClight.State →
    List Clight.Statement →
    ToClight.State →
    model.Memory →
    model.Memory →
    Prop where
  | nil
      (loweringState : ToClight.State)
      (memory : model.Memory) :
      GeneratedBoxedArgumentExecutionResources directContext model
        clightContext generatedLocal functionEntry function continuation
        locals temps arrayBlock arrayOffset clightSuffix
        [] [] loweringState [] loweringState memory memory
  | cons
      {entry : Lean.Compiler.LCNF.Param .impure × Nat}
      {entries : List (Lean.Compiler.LCNF.Param .impure × Nat)}
      {surfaceStatement : Surface.Statement}
      {surfaceStatements : List Surface.Statement}
      {initialLoweringState middleLoweringState
        finalLoweringState : ToClight.State}
      {tailClightStatements : List Clight.Statement}
      {initialMemory middleMemory finalMemory : model.Memory}
      {destinationIdentifier : Clight.Ident}
      {destinationBlock : model.Block}
      {indexExpression : Clight.Expr}
      {elementType : Clight.CType}
      {rightValue : model.Value}
      (head :
        SemanticBridge.BoxedArgumentEntryLowering directContext
          clightContext entry surfaceStatement initialLoweringState
          middleLoweringState
          (.sequence .skip
            (.assign
              (.variable destinationIdentifier elementType)
              (.dereference
                (.binary .add
                  (ToClight.decayArray
                    (ToClight.localExpr generatedLocal.binding))
                  indexExpression
                  (ToClight.pointerType elementType))
                elementType))))
      (argumentCertificate :
        SemanticBridge.GeneratedLocalValueCertificate model generatedLocal
          locals initialMemory
          (model.pointerValue arrayBlock arrayOffset))
      (destinationLookup :
        locals destinationIdentifier =
          some (destinationBlock, elementType))
      (elementDereference :
        model.dereference elementType initialMemory arrayBlock
          (boxedArgumentElementOffset model elementType arrayOffset
            entry.2)
          model.fullBitfield rightValue)
      (castedValue :
        ClightSemantics.CastedValue model elementType rightValue)
      (assignment :
        model.assign elementType initialMemory destinationBlock
          model.zeroOffset model.fullBitfield rightValue middleMemory)
      (tail :
        GeneratedBoxedArgumentExecutionResources directContext model
          clightContext generatedLocal functionEntry function continuation
          locals temps arrayBlock arrayOffset clightSuffix
          entries surfaceStatements middleLoweringState
          tailClightStatements finalLoweringState
          middleMemory finalMemory)
      (tailNonempty :
        Clight.Statement.sourceSeq
          (tailClightStatements ++ clightSuffix) ≠ .skip) :
      GeneratedBoxedArgumentExecutionResources directContext model
        clightContext generatedLocal functionEntry function continuation
        locals temps arrayBlock arrayOffset clightSuffix
        (entry :: entries) (surfaceStatement :: surfaceStatements)
        initialLoweringState
        (.sequence .skip
            (.assign
              (.variable destinationIdentifier elementType)
              (.dereference
                (.binary .add
                  (ToClight.decayArray
                    (ToClight.localExpr generatedLocal.binding))
                  indexExpression
                  (ToClight.pointerType elementType))
                elementType)) ::
          tailClightStatements)
        finalLoweringState initialMemory finalMemory

/--
Memory operations for the generated boxed-argument prefix, without repeating
the `_args` value certificate at every declaration. The lowering
later supplies the exact destination-identifier separation needed to preserve
that certificate through these assignments.
-/
inductive GeneratedBoxedArgumentStoreResources
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    {bindingLoweringState : ToClight.State}
    (generatedLocal :
      SemanticBridge.GeneratedLocalBindingCertificate clightContext
        bindingLoweringState (.pointer .leanObjectPointer) "_args")
    (locals : ClightSemantics.LocalEnvironment model)
    (arrayBlock : model.Block)
    (arrayOffset : model.Offset)
    (clightSuffix : List Clight.Statement) :
    List (Lean.Compiler.LCNF.Param .impure × Nat) →
    List Surface.Statement →
    List Clight.Statement →
    model.Memory →
    model.Memory →
    Prop where
  | nil
      (memory : model.Memory) :
      GeneratedBoxedArgumentStoreResources model clightContext
        generatedLocal locals arrayBlock arrayOffset clightSuffix
        [] [] [] memory memory
  | cons
      {entry : Lean.Compiler.LCNF.Param .impure × Nat}
      {entries : List (Lean.Compiler.LCNF.Param .impure × Nat)}
      {surfaceStatement : Surface.Statement}
      {surfaceStatements : List Surface.Statement}
      {tailClightStatements : List Clight.Statement}
      {initialMemory middleMemory finalMemory : model.Memory}
      {destinationIdentifier : Clight.Ident}
      {destinationBlock : model.Block}
      {indexExpression : Clight.Expr}
      {elementType : Clight.CType}
      {rightValue : model.Value}
      (destinationLookup :
        locals destinationIdentifier =
          some (destinationBlock, elementType))
      (elementDereference :
        model.dereference elementType initialMemory arrayBlock
          (boxedArgumentElementOffset model elementType arrayOffset
            entry.2)
          model.fullBitfield rightValue)
      (castedValue :
        ClightSemantics.CastedValue model elementType rightValue)
      (assignment :
        model.assign elementType initialMemory destinationBlock
          model.zeroOffset model.fullBitfield rightValue middleMemory)
      (tail :
        GeneratedBoxedArgumentStoreResources model clightContext
          generatedLocal locals arrayBlock arrayOffset clightSuffix
          entries surfaceStatements tailClightStatements
          middleMemory finalMemory)
      (tailNonempty :
        Clight.Statement.sourceSeq
          (tailClightStatements ++ clightSuffix) ≠ .skip) :
      GeneratedBoxedArgumentStoreResources model clightContext
        generatedLocal locals arrayBlock arrayOffset clightSuffix
        (entry :: entries) (surfaceStatement :: surfaceStatements)
        (.sequence .skip
            (.assign
              (.variable destinationIdentifier elementType)
              (.dereference
                (.binary .add
                  (ToClight.decayArray
                    (ToClight.localExpr generatedLocal.binding))
                  indexExpression
                  (ToClight.pointerType elementType))
                elementType)) ::
          tailClightStatements)
        initialMemory finalMemory

/--
The concrete function-entry local selected by every generated boxed-argument
destination. This certificate contains no memory transition: it only connects
the exact emitted Clight assignment shape to the corresponding local block.
-/
inductive GeneratedBoxedArgumentDestinationLocals
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    {bindingLoweringState : ToClight.State}
    (generatedLocal :
      SemanticBridge.GeneratedLocalBindingCertificate clightContext
        bindingLoweringState (.pointer .leanObjectPointer) "_args")
    (locals : ClightSemantics.LocalEnvironment model) :
    List (Lean.Compiler.LCNF.Param .impure × Nat) →
    List Surface.Statement →
    List Clight.Statement →
    Prop where
  | nil :
      GeneratedBoxedArgumentDestinationLocals model clightContext
        generatedLocal locals [] [] []
  | cons
      {entry : Lean.Compiler.LCNF.Param .impure × Nat}
      {entries : List (Lean.Compiler.LCNF.Param .impure × Nat)}
      {surfaceStatement : Surface.Statement}
      {surfaceStatements : List Surface.Statement}
      {tailClightStatements : List Clight.Statement}
      {destinationIdentifier : Clight.Ident}
      {destinationBlock : model.Block}
      {indexExpression : Clight.Expr}
      {elementType : Clight.CType}
      (destinationLookup :
        locals destinationIdentifier =
          some (destinationBlock, elementType))
      (tail :
        GeneratedBoxedArgumentDestinationLocals model clightContext
          generatedLocal locals entries surfaceStatements
          tailClightStatements) :
      GeneratedBoxedArgumentDestinationLocals model clightContext
        generatedLocal locals
        (entry :: entries)
        (surfaceStatement :: surfaceStatements)
        (.sequence .skip
            (.assign
              (.variable destinationIdentifier elementType)
              (.dereference
                (.binary .add
                  (ToClight.decayArray
                    (ToClight.localExpr generatedLocal.binding))
                  indexExpression
                  (ToClight.pointerType elementType))
                elementType)) ::
          tailClightStatements)

/--
The automatic-variable membership certificate from the lowering
becomes a concrete local-block certificate after CompCert function entry.
-/
theorem GeneratedBoxedArgumentDestinationLocals.ofDestinationMembers
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {clightContext : ToClight.Context}
    {bindingLoweringState : ToClight.State}
    {generatedLocal :
      SemanticBridge.GeneratedLocalBindingCertificate clightContext
        bindingLoweringState (.pointer .leanObjectPointer) "_args"}
    {function : Clight.Function}
    {arguments : List model.Value}
    {initialMemory finalMemory : model.Memory}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {entries : List (Lean.Compiler.LCNF.Param .impure × Nat)}
    {surfaceStatements : List Surface.Statement}
    {clightStatements : List Clight.Statement}
    (members :
      SemanticBridge.BoxedArgumentDestinationMembers generatedLocal.binding
        function.variables entries surfaceStatements clightStatements)
    (functionEntry :
      ClightSemantics.FunctionEntry1 model allocator function arguments
        initialMemory locals temps finalMemory) :
    GeneratedBoxedArgumentDestinationLocals model clightContext
      generatedLocal locals entries surfaceStatements clightStatements := by
  induction members with
  | nil =>
      exact .nil
  | @cons entry entries surfaceStatement surfaceStatements
      tailClightStatements destinationIdentifier indexExpression elementType
      member tail inductionHypothesis =>
      obtain ⟨destinationBlock, destinationLookup⟩ :=
        functionEntry.variableLookup member
      exact .cons destinationLookup inductionHypothesis

/-- Values admitted in the argument array. Lean stores both heap pointers
and tagged machine words in locals of type `lean_object *`. The cast
condition is required for each element in every memory. -/
structure ArgumentWords where
  Element : ClightSemantics.Model → ToClight.Context → Type
  value : ∀ {model context}, Element model context → model.Value
  casted : ∀ {model context}, ClightSemantics.PointerMemoryLaws model →
    ∀ element : Element model context, ClightSemantics.CastedValue model
      (ToClight.pointerType context.leanObjectType) (value element)

namespace ArgumentWords

/-- The original convention represents every argument by a block and offset. -/
abbrev pointers : ArgumentWords where
  Element model _ := model.Block × model.Offset
  value {model _} element := model.pointerValue element.1 element.2
  casted laws element := laws.pointerCasted _ _ element.1 element.2

/-- An object word can be any value whose cast at the parameter type returns
the same word. In the concrete model this includes tagged scalars. -/
abbrev objects : ArgumentWords where
  Element model context := {v : model.Value // ClightSemantics.CastedValue model
    (ToClight.pointerType context.leanObjectType) v}
  value element := element.val
  casted _ element := element.property

variable (words : ArgumentWords)

/-- Each subscript of the incoming array reads the prescribed word. -/
def Initialized (model : ClightSemantics.Model) (context : ToClight.Context)
    (count : Nat) (block : model.Block) (offset : model.Offset)
    (values : Nat → words.Element model context) (memory : model.Memory) : Prop :=
  ∀ i < count, model.dereference (ToClight.pointerType context.leanObjectType) memory block
    (boxedArgumentElementOffset model (ToClight.pointerType context.leanObjectType) offset i)
    model.fullBitfield (words.value (values i))

end ArgumentWords

/--
Initialized boxed arguments, writable pointer locals, and the
lowering construct all memory transitions for the generated unpack prefix.

The only block-separation premise says that the incoming argument array is not
one of the freshly allocated function-local blocks. The pointer-memory laws
`pointerMemoryLaws` supply store availability and preservation after each
recursively generated assignment.
-/
theorem GeneratedBoxedArgumentDestinationLocals.existsWordStores
    (words : ArgumentWords)
    {directContext : Direct.Context}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {bindingLoweringState : ToClight.State}
    {generatedLocal :
      SemanticBridge.GeneratedLocalBindingCertificate clightContext
        bindingLoweringState (.pointer .leanObjectPointer) "_args"}
    {locals : ClightSemantics.LocalEnvironment model}
    {arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    {values : Nat → words.Element model clightContext}
    {count : Nat}
    {clightSuffix : List Clight.Statement}
    {entries : List (Lean.Compiler.LCNF.Param .impure × Nat)}
    {surfaceStatements : List Surface.Statement}
    {initialLoweringState finalLoweringState : ToClight.State}
    {clightStatements : List Clight.Statement}
    {initialMemory : model.Memory}
    (pointerMemoryLaws :
      ClightSemantics.PointerMemoryLaws model)
    (lowering :
      SemanticBridge.BoxedArgumentListStoreLowering directContext
        clightContext generatedLocal.binding entries surfaceStatements
        initialLoweringState clightStatements finalLoweringState)
    (destinations :
      GeneratedBoxedArgumentDestinationLocals model clightContext
        generatedLocal locals entries surfaceStatements clightStatements)
    (storesAvailable :
      ClightSemantics.PointerLocalStoreAvailable model locals initialMemory)
    (initialized :
      words.Initialized model clightContext count
        arrayBlock arrayOffset values initialMemory)
    (entriesBounded :
      ∀ entry ∈ entries, entry.2 < count)
    (arrayBlockDistinct :
      ∀ {identifier : Clight.Ident}
        {block : model.Block}
        {type : Clight.CType},
        locals identifier = some (block, type) →
          block ≠ arrayBlock)
    (suffixNonempty :
      ∀ statements : List Clight.Statement,
        Clight.Statement.sourceSeq
          (statements ++ clightSuffix) ≠ .skip) :
    ∃ finalMemory,
      GeneratedBoxedArgumentStoreResources model clightContext
        generatedLocal locals arrayBlock arrayOffset clightSuffix
        entries surfaceStatements clightStatements
        initialMemory finalMemory := by
  induction destinations generalizing initialLoweringState
      finalLoweringState initialMemory with
  | nil =>
      cases lowering
      exact ⟨initialMemory, .nil initialMemory⟩
  | @cons entry entries surfaceStatement surfaceStatements
      tailClightStatements destinationIdentifier destinationBlock
      indexExpression elementType destinationLookup tail
      inductionHypothesis =>
      cases lowering with
      | cons headLowering tailLowering =>
          obtain
            ⟨_headDestination, _headIndex, _headType, headEq,
              _elementTranslation, _argumentBefore, _argumentAfter,
              _statementShape⟩ :=
            headLowering
          have elementTypeEq :
              elementType =
                ToClight.pointerType clightContext.leanObjectType := by
            have actual := boxedArgumentEntry_elementType headEq
            have canonical :
                ToClight.ofType clightContext .leanObjectPointer =
                  .ok
                    (ToClight.pointerType
                      clightContext.leanObjectType) := by
              simp [Surface.CType.leanObjectPointer, ToClight.ofType,
                ToClight.pointerType, Bind.bind, Pure.pure, Except.bind,
                Except.pure]
            exact Except.ok.inj (actual.symm.trans canonical)
          subst elementType
          let rightValue := words.value (values entry.2)
          have pointerLookup :
              locals destinationIdentifier =
                some
                  (destinationBlock,
                    .pointer clightContext.leanObjectType Clight.noAttr) := by
            simpa [ToClight.pointerType] using destinationLookup
          obtain ⟨middleMemory, rawAssignment⟩ :=
            storesAvailable (value := rightValue) pointerLookup
          have assignment :
              model.assign
                  (ToClight.pointerType clightContext.leanObjectType)
                  initialMemory destinationBlock model.zeroOffset
                  model.fullBitfield rightValue middleMemory := by
            simpa [ToClight.pointerType] using rawAssignment
          have castedValue :
              ClightSemantics.CastedValue model
                (ToClight.pointerType clightContext.leanObjectType)
                rightValue :=
            words.casted pointerMemoryLaws (values entry.2)
          have nextStoresAvailable :
              ClightSemantics.PointerLocalStoreAvailable model locals
                middleMemory := by
            intro identifier block pointee attributes value lookup
            exact
              pointerMemoryLaws.pointerAssignmentPreservesLocalStoreAvailability
                (locals := locals) storesAvailable assignment lookup
          have nextInitialized :
              words.Initialized model clightContext count
                arrayBlock arrayOffset values middleMemory :=
            fun i below =>
              pointerMemoryLaws.pointerAssignmentPreservesOtherPointer
                (arrayBlockDistinct destinationLookup) assignment (initialized i below)
          obtain ⟨finalMemory, tailResources⟩ :=
            inductionHypothesis tailLowering nextStoresAvailable
              nextInitialized
              (fun tailEntry member =>
                entriesBounded tailEntry (List.mem_cons_of_mem entry member))
          exact
            ⟨finalMemory,
              .cons destinationLookup
                (initialized entry.2 (entriesBounded entry (by simp)))
                castedValue assignment tailResources
                (suffixNonempty tailClightStatements)⟩

@[inherit_doc GeneratedBoxedArgumentDestinationLocals.existsWordStores]
theorem GeneratedBoxedArgumentDestinationLocals.existsStoreResources :
    type_of% (@GeneratedBoxedArgumentDestinationLocals.existsWordStores .pointers) :=
  @GeneratedBoxedArgumentDestinationLocals.existsWordStores .pointers

/--
Memory-side resources for the generated boxed-argument declaration prefix.
The exact statement shapes are retained in the indices, while
emission and checked-lowering evidence are supplied once for the complete
list by `BoxedArgumentListStoreLowering`.
-/
inductive GeneratedBoxedArgumentMemoryResources
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    {bindingLoweringState : ToClight.State}
    (generatedLocal :
      SemanticBridge.GeneratedLocalBindingCertificate clightContext
        bindingLoweringState (.pointer .leanObjectPointer) "_args")
    (locals : ClightSemantics.LocalEnvironment model)
    (arrayBlock : model.Block)
    (arrayOffset : model.Offset)
    (clightSuffix : List Clight.Statement) :
    List (Lean.Compiler.LCNF.Param .impure × Nat) →
    List Surface.Statement →
    List Clight.Statement →
    model.Memory →
    model.Memory →
    Prop where
  | nil
      (memory : model.Memory) :
      GeneratedBoxedArgumentMemoryResources model clightContext
        generatedLocal locals arrayBlock arrayOffset clightSuffix
        [] [] [] memory memory
  | cons
      {entry : Lean.Compiler.LCNF.Param .impure × Nat}
      {entries : List (Lean.Compiler.LCNF.Param .impure × Nat)}
      {surfaceStatement : Surface.Statement}
      {surfaceStatements : List Surface.Statement}
      {tailClightStatements : List Clight.Statement}
      {initialMemory middleMemory finalMemory : model.Memory}
      {destinationIdentifier : Clight.Ident}
      {destinationBlock : model.Block}
      {indexExpression : Clight.Expr}
      {elementType : Clight.CType}
      {rightValue : model.Value}
      (argumentCertificate :
        SemanticBridge.GeneratedLocalValueCertificate model generatedLocal
          locals initialMemory
          (model.pointerValue arrayBlock arrayOffset))
      (destinationLookup :
        locals destinationIdentifier =
          some (destinationBlock, elementType))
      (elementDereference :
        model.dereference elementType initialMemory arrayBlock
          (boxedArgumentElementOffset model elementType arrayOffset
            entry.2)
          model.fullBitfield rightValue)
      (castedValue :
        ClightSemantics.CastedValue model elementType rightValue)
      (assignment :
        model.assign elementType initialMemory destinationBlock
          model.zeroOffset model.fullBitfield rightValue middleMemory)
      (tail :
        GeneratedBoxedArgumentMemoryResources model clightContext
          generatedLocal locals arrayBlock arrayOffset clightSuffix
          entries surfaceStatements tailClightStatements
          middleMemory finalMemory)
      (tailNonempty :
        Clight.Statement.sourceSeq
          (tailClightStatements ++ clightSuffix) ≠ .skip) :
      GeneratedBoxedArgumentMemoryResources model clightContext
        generatedLocal locals arrayBlock arrayOffset clightSuffix
        (entry :: entries) (surfaceStatement :: surfaceStatements)
        (.sequence .skip
            (.assign
              (.variable destinationIdentifier elementType)
              (.dereference
                (.binary .add
                  (ToClight.decayArray
                    (ToClight.localExpr generatedLocal.binding))
                  indexExpression
                  (ToClight.pointerType elementType))
                elementType)) ::
          tailClightStatements)
        initialMemory finalMemory

section MemoryResources

variable
    {directContext : Direct.Context}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {bindingLoweringState : ToClight.State}
    {generatedLocal :
      SemanticBridge.GeneratedLocalBindingCertificate clightContext
        bindingLoweringState (.pointer .leanObjectPointer) "_args"}
    {locals : ClightSemantics.LocalEnvironment model}
    {arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    {clightSuffix : List Clight.Statement}
    {entries : List (Lean.Compiler.LCNF.Param .impure × Nat)}
    {surfaceStatements : List Surface.Statement}
    {initialLoweringState finalLoweringState : ToClight.State}
    {clightStatements : List Clight.Statement}
    {initialMemory finalMemory : model.Memory}
    (sourceIdentifiersInjective :
      clightContext.SourceIdentifiersInjective)
    (argumentIdentifier :
      clightContext.identifier "_args" =
        some generatedLocal.binding.identifier)

include directContext model clightContext bindingLoweringState generatedLocal locals arrayBlock
    arrayOffset clightSuffix entries surfaceStatements initialLoweringState finalLoweringState
    clightStatements initialMemory finalMemory sourceIdentifiersInjective argumentIdentifier

/--
One post-entry `_args` value certificate is sufficient for the complete
generated declaration prefix. Checked lowering proves that every destination
has a different source name and Clight identifier; distinct local allocation
and assignment separation then preserve the shared pointer after each store.
-/
theorem GeneratedBoxedArgumentStoreResources.memoryResources
    (separation :
      ClightSemantics.AssignmentSeparation model)
    (blocksInjective :
      locals.BlocksInjective)
    (argumentCastedValue :
      ClightSemantics.CastedValue model generatedLocal.binding.type
        (model.pointerValue arrayBlock arrayOffset))
    (lowering :
      SemanticBridge.BoxedArgumentListStoreLowering directContext
        clightContext generatedLocal.binding entries surfaceStatements
        initialLoweringState clightStatements finalLoweringState)
    (argumentCertificate :
      SemanticBridge.GeneratedLocalValueCertificate model generatedLocal
        locals initialMemory
        (model.pointerValue arrayBlock arrayOffset))
    (resources :
      GeneratedBoxedArgumentStoreResources model clightContext
        generatedLocal locals arrayBlock arrayOffset clightSuffix
        entries surfaceStatements clightStatements
        initialMemory finalMemory) :
    GeneratedBoxedArgumentMemoryResources model clightContext
      generatedLocal locals arrayBlock arrayOffset clightSuffix
      entries surfaceStatements clightStatements
      initialMemory finalMemory := by
  induction resources generalizing initialLoweringState
      finalLoweringState with
  | nil memory =>
      exact .nil memory
  | @cons entry entries surfaceStatement surfaceStatements
      tailClightStatements initialMemory middleMemory finalMemory
      destinationIdentifier destinationBlock indexExpression elementType
      rightValue destinationLookup elementDereference castedValue
      assignment tail tailNonempty inductionHypothesis =>
      cases lowering with
      | cons headLowering tailLowering =>
          obtain
            ⟨_headDestination, _headIndex, _headType, headEq,
              _elementTranslation, _argumentBefore, _argumentAfter,
              _statementShape⟩ :=
            headLowering
          have identifiersDistinct :
              destinationIdentifier ≠
                generatedLocal.binding.identifier :=
            boxedArgumentEntry_destinationIdentifier_ne
              sourceIdentifiersInjective argumentIdentifier headEq
          have blocksDistinct :
              ∀ {readBlock},
                locals generatedLocal.binding.identifier =
                    some (readBlock, generatedLocal.binding.type) →
                destinationBlock ≠ readBlock := by
            intro readBlock argumentLookup blocksEqual
            exact identifiersDistinct
              (blocksInjective destinationLookup argumentLookup
                blocksEqual)
          have nextArgumentCertificate :
              SemanticBridge.GeneratedLocalValueCertificate model
                generatedLocal locals middleMemory
                (model.pointerValue arrayBlock arrayOffset) :=
            argumentCertificate.preservedByOtherAssignment
              separation blocksDistinct assignment
              (argumentCastedValue.cast middleMemory)
          exact
            .cons argumentCertificate destinationLookup
              elementDereference castedValue assignment
              (inductionHypothesis tailLowering nextArgumentCertificate)
              tailNonempty

/--
Pointer-specific form of `memoryResources`. It uses only the exact CompCert
facts needed by boxed unpacking: pointer canonicality and
preservation of a full-width pointer read across a full-width pointer store
to a distinct local block.
-/
theorem GeneratedBoxedArgumentStoreResources.memoryResourcesWithPointerLaws
    (pointerMemoryLaws :
      ClightSemantics.PointerMemoryLaws model)
    (blocksInjective :
      locals.BlocksInjective)
    (lowering :
      SemanticBridge.BoxedArgumentListStoreLowering directContext
        clightContext generatedLocal.binding entries surfaceStatements
        initialLoweringState clightStatements finalLoweringState)
    (argumentCertificate :
      SemanticBridge.GeneratedLocalValueCertificate model generatedLocal
        locals initialMemory
        (model.pointerValue arrayBlock arrayOffset))
    (resources :
      GeneratedBoxedArgumentStoreResources model clightContext
        generatedLocal locals arrayBlock arrayOffset clightSuffix
        entries surfaceStatements clightStatements
        initialMemory finalMemory) :
    GeneratedBoxedArgumentMemoryResources model clightContext
      generatedLocal locals arrayBlock arrayOffset clightSuffix
      entries surfaceStatements clightStatements
      initialMemory finalMemory := by
  induction resources generalizing initialLoweringState
      finalLoweringState with
  | nil memory =>
      exact .nil memory
  | @cons entry entries surfaceStatement surfaceStatements
      tailClightStatements initialMemory middleMemory finalMemory
      destinationIdentifier destinationBlock indexExpression elementType
      rightValue destinationLookup elementDereference castedValue
      assignment tail tailNonempty inductionHypothesis =>
      cases lowering with
      | cons headLowering tailLowering =>
          obtain
            ⟨_headDestination, _headIndex, _headType, headEq,
              _elementTranslation, _argumentBefore, _argumentAfter,
              _statementShape⟩ :=
            headLowering
          have identifiersDistinct :
              destinationIdentifier ≠
                generatedLocal.binding.identifier :=
            boxedArgumentEntry_destinationIdentifier_ne
              sourceIdentifiersInjective argumentIdentifier headEq
          have blocksDistinct :
              ∀ {readBlock},
                locals generatedLocal.binding.identifier =
                    some (readBlock, generatedLocal.binding.type) →
                destinationBlock ≠ readBlock := by
            intro readBlock argumentLookup blocksEqual
            exact identifiersDistinct
              (blocksInjective destinationLookup argumentLookup
                blocksEqual)
          have elementTypeEq :
              elementType =
                ToClight.pointerType clightContext.leanObjectType := by
            have actual := boxedArgumentEntry_elementType headEq
            have canonical :
                ToClight.ofType clightContext .leanObjectPointer =
                  .ok
                    (ToClight.pointerType
                      clightContext.leanObjectType) := by
              simp [Surface.CType.leanObjectPointer, ToClight.ofType,
                ToClight.pointerType, Bind.bind, Pure.pure, Except.bind,
                Except.pure]
            exact Except.ok.inj (actual.symm.trans canonical)
          have argumentTypeEq :
              generatedLocal.binding.type =
                ToClight.pointerType elementType :=
            boxedArgumentBindingType headEq
          have nextArgumentCertificate :
              SemanticBridge.GeneratedLocalValueCertificate model
                generatedLocal locals middleMemory
                (model.pointerValue arrayBlock arrayOffset) := by
            obtain
              ⟨argumentBlock, argumentLookup, argumentDereference,
                _argumentCast⟩ :=
              argumentCertificate.evidence
            have preserved :
                model.dereference
                    (ToClight.pointerType elementType)
                    middleMemory argumentBlock model.zeroOffset
                    model.fullBitfield
                    (model.pointerValue arrayBlock arrayOffset) := by
              exact
                pointerMemoryLaws.pointerAssignmentPreservesOtherPointer
                  (blocksDistinct argumentLookup)
                  (by
                    simpa [ToClight.pointerType, elementTypeEq] using
                      assignment)
                  (by
                    simpa [ToClight.pointerType, argumentTypeEq] using
                      argumentDereference)
            exact {
              evidence :=
                ⟨argumentBlock, argumentLookup,
                  by simpa [argumentTypeEq] using preserved,
                  by
                    simpa [argumentTypeEq, ToClight.pointerType] using
                      (pointerMemoryLaws.pointerCasted elementType
                        Clight.noAttr arrayBlock arrayOffset).cast
                        middleMemory⟩
            }
          exact
            .cons argumentCertificate destinationLookup
              elementDereference castedValue assignment
              (inductionHypothesis tailLowering nextArgumentCertificate)
              tailNonempty

end MemoryResources

section MemoryResourcesOfSingletonFunctionEntry

variable
    {directContext : Direct.Context}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {bindingLoweringState : ToClight.State}
    {generatedLocal :
      SemanticBridge.GeneratedLocalBindingCertificate clightContext
        bindingLoweringState (.pointer .leanObjectPointer) "_args"}
    {allocator : ClightSemantics.LocalAllocator model}
    {function : Clight.Function}
    {arguments : List model.Value}
    {callMemory initialMemory finalMemory : model.Memory}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    {clightSuffix : List Clight.Statement}
    {entries : List (Lean.Compiler.LCNF.Param .impure × Nat)}
    {surfaceStatements : List Surface.Statement}
    {initialLoweringState finalLoweringState : ToClight.State}
    {clightStatements : List Clight.Statement}
    (sourceIdentifiersInjective :
      clightContext.SourceIdentifiersInjective)
    (argumentIdentifier :
      clightContext.identifier "_args" =
        some generatedLocal.binding.identifier)

include directContext model clightContext bindingLoweringState generatedLocal allocator function
    arguments callMemory initialMemory finalMemory locals temps arrayBlock arrayOffset clightSuffix
    entries surfaceStatements initialLoweringState finalLoweringState clightStatements
    sourceIdentifiersInjective argumentIdentifier

/--
The exact singleton boxed entry plus the checked CompCert pointer and
allocation laws provide every memory-side premise for the complete generated
unpacking prefix.
-/
theorem GeneratedBoxedArgumentStoreResources.memoryResourcesOfSingletonFunctionEntry
    (pointerMemoryLaws :
      ClightSemantics.PointerMemoryLaws model)
    (entryBlocksInjective :
      ClightSemantics.FunctionEntry1LocalBlocksInjective model allocator)
    (entry :
      ClightSemantics.FunctionEntry1 model allocator function arguments
        callMemory locals temps initialMemory)
    (parameters_eq :
      function.parameters =
        [(generatedLocal.binding.identifier,
          generatedLocal.binding.type)])
    (arguments_eq :
      arguments =
        [model.pointerValue arrayBlock arrayOffset])
    (lowering :
      SemanticBridge.BoxedArgumentListStoreLowering directContext
        clightContext generatedLocal.binding entries surfaceStatements
        initialLoweringState clightStatements finalLoweringState)
    (resources :
      GeneratedBoxedArgumentStoreResources model clightContext
        generatedLocal locals arrayBlock arrayOffset clightSuffix
        entries surfaceStatements clightStatements
        initialMemory finalMemory) :
    GeneratedBoxedArgumentMemoryResources model clightContext
      generatedLocal locals arrayBlock arrayOffset clightSuffix
      entries surfaceStatements clightStatements
      initialMemory finalMemory := by
  have bindingTypeEq :
      generatedLocal.binding.type =
        ToClight.pointerType
          (ToClight.pointerType clightContext.leanObjectType) :=
    boxedArgumentsBindingType
  have argumentReadback :
      ClightSemantics.AssignmentReadback model
        generatedLocal.binding.type
        (model.pointerValue arrayBlock arrayOffset) := by
    rw [bindingTypeEq]
    exact
      pointerMemoryLaws.pointerAssignmentReadback
        (ToClight.pointerType clightContext.leanObjectType)
        Clight.noAttr arrayBlock arrayOffset
  obtain ⟨argumentBlock, argumentLookup, argumentDereference⟩ :=
    entry.singletonParameterDereference parameters_eq arguments_eq
      argumentReadback
  have argumentCertificate :
      SemanticBridge.GeneratedLocalValueCertificate model generatedLocal
        locals initialMemory
        (model.pointerValue arrayBlock arrayOffset) := {
    evidence :=
      ⟨argumentBlock, argumentLookup, argumentDereference,
        by
          simpa [bindingTypeEq, ToClight.pointerType] using
            (pointerMemoryLaws.pointerCasted
              (ToClight.pointerType clightContext.leanObjectType)
              Clight.noAttr arrayBlock arrayOffset).cast
              initialMemory⟩
  }
  exact
    resources.memoryResourcesWithPointerLaws
      sourceIdentifiersInjective argumentIdentifier pointerMemoryLaws
      (entryBlocksInjective entry) lowering argumentCertificate

/--
The single `_args` certificate used above is itself derived from CompCert's
`function_entry1`: allocation fixes its local block, parameter binding stores
the incoming pointer there, and scalar readback makes it available to the
first generated declaration.
-/
theorem GeneratedBoxedArgumentStoreResources.memoryResourcesOfFunctionEntry1
    (separation :
      ClightSemantics.AssignmentSeparation model)
    (blocksInjective :
      locals.BlocksInjective)
    (argumentCastedValue :
      ClightSemantics.CastedValue model generatedLocal.binding.type
        (model.pointerValue arrayBlock arrayOffset))
    (entry :
      ClightSemantics.FunctionEntry1 model allocator function arguments
        callMemory locals temps initialMemory)
    (member :
      ClightSemantics.ParameterValueMember
        generatedLocal.binding.identifier generatedLocal.binding.type
        (model.pointerValue arrayBlock arrayOffset)
        function.parameters arguments)
    (readback :
      ClightSemantics.AssignmentReadback model generatedLocal.binding.type
        (model.pointerValue arrayBlock arrayOffset))
    (lowering :
      SemanticBridge.BoxedArgumentListStoreLowering directContext
        clightContext generatedLocal.binding entries surfaceStatements
        initialLoweringState clightStatements finalLoweringState)
    (resources :
      GeneratedBoxedArgumentStoreResources model clightContext
        generatedLocal locals arrayBlock arrayOffset clightSuffix
        entries surfaceStatements clightStatements
        initialMemory finalMemory) :
    GeneratedBoxedArgumentMemoryResources model clightContext
      generatedLocal locals arrayBlock arrayOffset clightSuffix
      entries surfaceStatements clightStatements
      initialMemory finalMemory := by
  have argumentCertificate :
      SemanticBridge.GeneratedLocalValueCertificate model generatedLocal
        locals initialMemory
        (model.pointerValue arrayBlock arrayOffset) :=
    generatedLocal.parameterValueCertificate entry separation
      blocksInjective member readback
      (argumentCastedValue.cast initialMemory)
  exact
    resources.memoryResources sourceIdentifiersInjective
      argumentIdentifier separation blocksInjective
      argumentCastedValue lowering argumentCertificate

end MemoryResourcesOfSingletonFunctionEntry

/--
One store-lowering certificate plus the memory-side
resources reconstructs the execution resources expected by the semantic
prefix theorem. No per-entry emission or lowering equations remain as
separate caller premises.
-/
theorem GeneratedBoxedArgumentMemoryResources.executionResources
    {directContext : Direct.Context}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {bindingLoweringState : ToClight.State}
    {generatedLocal :
      SemanticBridge.GeneratedLocalBindingCertificate clightContext
        bindingLoweringState (.pointer .leanObjectPointer) "_args"}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    {clightSuffix : List Clight.Statement}
    {entries : List (Lean.Compiler.LCNF.Param .impure × Nat)}
    {surfaceStatements : List Surface.Statement}
    {initialLoweringState finalLoweringState : ToClight.State}
    {clightStatements : List Clight.Statement}
    {initialMemory finalMemory : model.Memory}
    (lowering :
      SemanticBridge.BoxedArgumentListStoreLowering directContext
        clightContext generatedLocal.binding entries surfaceStatements
        initialLoweringState clightStatements finalLoweringState)
    (resources :
      GeneratedBoxedArgumentMemoryResources model clightContext
        generatedLocal locals arrayBlock arrayOffset clightSuffix
        entries surfaceStatements clightStatements
        initialMemory finalMemory) :
    GeneratedBoxedArgumentExecutionResources directContext model
      clightContext generatedLocal functionEntry function continuation
      locals temps arrayBlock arrayOffset clightSuffix
      entries surfaceStatements initialLoweringState clightStatements
      finalLoweringState initialMemory finalMemory := by
  induction resources generalizing initialLoweringState
      finalLoweringState with
  | nil memory =>
      cases lowering
      exact .nil initialLoweringState memory
  | @cons entry entries surfaceStatement surfaceStatements
      tailClightStatements initialMemory middleMemory finalMemory
      destinationIdentifier destinationBlock indexExpression elementType
      rightValue argumentCertificate destinationLookup
      elementDereference castedValue assignment tail tailNonempty
      inductionHypothesis =>
      cases lowering with
      | cons headLowering tailLowering =>
          obtain
            ⟨_headDestination, _headIndex, _headType, headEq,
              _elementTranslation, _argumentBefore, _argumentAfter,
              _statementShape⟩ :=
            headLowering
          exact
            .cons headEq argumentCertificate destinationLookup
              elementDereference castedValue assignment
              (inductionHypothesis tailLowering) tailNonempty

/--
The exact checked store lowering, generated-variable membership, and concrete
CompCert function-entry laws construct the complete boxed-argument execution
resources. No assignment successor memories are supplied by the caller.
-/
theorem GeneratedBoxedArgumentDestinationLocals.existsWordResources
    (words : ArgumentWords)
    {directContext : Direct.Context}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {bindingLoweringState : ToClight.State}
    {generatedLocal :
      SemanticBridge.GeneratedLocalBindingCertificate clightContext
        bindingLoweringState (.pointer .leanObjectPointer) "_args"}
    {allocator : ClightSemantics.LocalAllocator model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {arguments : List model.Value}
    {callMemory initialMemory : model.Memory}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {continuation : ClightSemantics.Continuation model}
    {arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    {values : Nat → words.Element model clightContext}
    {count : Nat}
    {argumentPointee : Clight.CType}
    {argumentAttributes : Clight.Attr}
    {clightSuffix : List Clight.Statement}
    {entries : List (Lean.Compiler.LCNF.Param .impure × Nat)}
    {surfaceStatements : List Surface.Statement}
    {initialLoweringState finalLoweringState : ToClight.State}
    {clightStatements : List Clight.Statement}
    (sourceIdentifiersInjective :
      clightContext.SourceIdentifiersInjective)
    (argumentIdentifier :
      clightContext.identifier "_args" =
        some generatedLocal.binding.identifier)
    (pointerMemoryLaws :
      ClightSemantics.PointerMemoryLaws model)
    (entryBlocksInjective :
      ClightSemantics.FunctionEntry1LocalBlocksInjective model allocator)
    (entryPointerLocalStoresAvailable :
      ClightSemantics.FunctionEntry1PointerLocalStoresAvailable
        model allocator)
    (entryPreexistingBlockDistinctFromLocals :
      ClightSemantics.FunctionEntry1PreexistingBlockDistinctFromLocals
        model allocator)
    (entry :
      ClightSemantics.FunctionEntry1 model allocator function arguments
        callMemory locals temps initialMemory)
    (parameters_eq :
      function.parameters =
        [(generatedLocal.binding.identifier,
          generatedLocal.binding.type)])
    (bindingType_eq :
      generatedLocal.binding.type =
        .pointer argumentPointee argumentAttributes)
    (arguments_eq :
      arguments =
        [model.pointerValue arrayBlock arrayOffset])
    (lowering :
      SemanticBridge.BoxedArgumentListStoreLowering directContext
        clightContext generatedLocal.binding entries surfaceStatements
        initialLoweringState clightStatements finalLoweringState)
    (members :
      SemanticBridge.BoxedArgumentDestinationMembers generatedLocal.binding
        function.variables entries surfaceStatements clightStatements)
    (arrayBlockValid :
      model.validBlock callMemory arrayBlock)
    (initialized :
      words.Initialized model clightContext count
        arrayBlock arrayOffset values initialMemory)
    (entriesBounded :
      ∀ entry ∈ entries, entry.2 < count)
    (suffixNonempty :
      ∀ statements : List Clight.Statement,
        Clight.Statement.sourceSeq
          (statements ++ clightSuffix) ≠ .skip) :
    ∃ finalMemory,
      GeneratedBoxedArgumentExecutionResources directContext model
        clightContext generatedLocal functionEntry function continuation
        locals temps arrayBlock arrayOffset clightSuffix
        entries surfaceStatements initialLoweringState clightStatements
        finalLoweringState initialMemory finalMemory := by
  have destinations :
      GeneratedBoxedArgumentDestinationLocals model clightContext
        generatedLocal locals entries surfaceStatements clightStatements :=
    GeneratedBoxedArgumentDestinationLocals.ofDestinationMembers members entry
  have pointerParameters :
      function.parameters =
        [(generatedLocal.binding.identifier,
          .pointer argumentPointee argumentAttributes)] := by
    simpa only [bindingType_eq] using parameters_eq
  have storesAvailable :
      ClightSemantics.PointerLocalStoreAvailable model locals initialMemory :=
    entryPointerLocalStoresAvailable entry pointerParameters arguments_eq
  have arrayBlockDistinct :
      ∀ {identifier : Clight.Ident}
        {block : model.Block}
        {type : Clight.CType},
        locals identifier = some (block, type) →
          block ≠ arrayBlock := by
    intro identifier block type lookup
    exact
      entryPreexistingBlockDistinctFromLocals entry arrayBlockValid lookup
  obtain ⟨finalMemory, storeResources⟩ :=
    destinations.existsWordStores words pointerMemoryLaws lowering
      storesAvailable initialized entriesBounded arrayBlockDistinct
      suffixNonempty
  have memoryResources :
      GeneratedBoxedArgumentMemoryResources model clightContext
        generatedLocal locals arrayBlock arrayOffset clightSuffix
        entries surfaceStatements clightStatements
        initialMemory finalMemory :=
    storeResources.memoryResourcesOfSingletonFunctionEntry
      sourceIdentifiersInjective argumentIdentifier pointerMemoryLaws
      entryBlocksInjective entry parameters_eq arguments_eq lowering
  exact
    ⟨finalMemory, memoryResources.executionResources lowering⟩

@[inherit_doc GeneratedBoxedArgumentDestinationLocals.existsWordResources]
theorem GeneratedBoxedArgumentDestinationLocals.existsExecutionResourcesOfSingletonFunctionEntry :
    type_of% (@GeneratedBoxedArgumentDestinationLocals.existsWordResources .pointers) :=
  @GeneratedBoxedArgumentDestinationLocals.existsWordResources .pointers

section StoreLowering

variable
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {basicInitialLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {bodyContinuation :
      ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {target : Lean.Compiler.LCNF.FunDecl .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      SemanticBridge.BasicBlockSimulation resultRelation directContext
        clightContext basicInitialLoweringState functionEntry
        lowered.function bodyContinuation targetLocals targetTemps
        targetMemory sourceJoins sourceState target.value sourceResult
        bodyTail}
    {generated :
      SemanticBridge.GeneratedCodeBodySimulation simulation}
    {label : Clight.Ident}
    {placement :
      SemanticBridge.GeneratedFunctionJoinPlacement generated label}

include rt model resultRelation directContext clightContext basicInitialLoweringState functionEntry
    lowered bodyContinuation targetLocals targetTemps targetMemory sourceJoins sourceState target
    sourceResult bodyTail simulation generated label placement

/--
For a successful real boxed function emission at `placement`, the emitted boxed-argument
declarations lower with stores into the generated `_args` local: the declarations are emitted
from the outer prefix of the placement, and `_args` is bound in the parameter state.
-/
theorem BoxedEntryEmission.storeLowering
    {baseContext : Direct.Context}
    {declaration : Lean.Compiler.LCNF.Decl .impure}
    {info : Direct.FunctionInfo}
    {sourceCode : Lean.Compiler.LCNF.Code .impure}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    (emission :
      BoxedEntryEmission directContext baseContext declaration clightContext
        placement.definition info sourceCode identifier clightType) :
    SemanticBridge.BoxedArgumentListStoreLowering directContext clightContext
      (placement.boxedParameterLocalBindingCertificate
        emission.requireFunction_eq emission.active emission.value_eq
        emission.boxed emission.emit_eq emission.identifier_eq
        emission.ofType_eq).binding
      declaration.params.toList.zipIdx placement.surfaceOuterBefore
      placement.parameterState placement.clightOuterBefore
      placement.codeInitialState := by
  obtain ⟨⟨hcontext, hinfo, hactive, hvalue, hemission⟩, hboxed,
    hidentifier, htype⟩ := emission
  let generatedLocal :=
    placement.boxedParameterLocalBindingCertificate
      hinfo hactive hvalue hboxed hemission hidentifier htype
  have outerEmission :
      Direct.boxedArgumentDeclarations directContext declaration =
        .ok placement.surfaceOuterBefore :=
    (placement.boxedOuterEmission
      hcontext hinfo hactive hvalue hboxed hemission).1
  have lowering :
      SemanticBridge.BoxedArgumentListLowering directContext clightContext
        declaration.params.toList.zipIdx placement.surfaceOuterBefore
        placement.parameterState placement.clightOuterBefore
        placement.codeInitialState :=
    SemanticBridge.boxedArgumentDeclarations_lowering
      outerEmission placement.outerBeforeLowering
  have argumentAtParameterState :
      ToClight.findLocal? "_args" placement.parameterState.locals =
        some generatedLocal.binding := by
    change
      ToClight.findLocal? "_args" placement.parameterState.locals =
        some {
          sourceName := "_args"
          identifier := identifier
          type := clightType
          kind := .variable
        }
    exact
      (placement.boxedParameter
        hinfo hactive hvalue hboxed hemission hidentifier htype).2
  have storeLowering :
      SemanticBridge.BoxedArgumentListStoreLowering directContext
        clightContext generatedLocal.binding
        declaration.params.toList.zipIdx placement.surfaceOuterBefore
        placement.parameterState placement.clightOuterBefore
        placement.codeInitialState :=
    SemanticBridge.BoxedArgumentListStoreLowering.ofLowering
      lowering argumentAtParameterState
  exact storeLowering

/--
For a successful real boxed function emission, the
declaration lowering and exact `_args` parameter binding are derived
automatically. Consequently, memory-side resources alone determine the
execution resources for the emitted outer prefix.
-/
theorem GeneratedBoxedArgumentMemoryResources.emittedExecutionResources
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {entryMemory outerMemory : model.Memory}
    {baseContext : Direct.Context}
    {declaration : Lean.Compiler.LCNF.Decl .impure}
    {info : Direct.FunctionInfo}
    {sourceCode : Lean.Compiler.LCNF.Code .impure}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    (emission :
      BoxedEntryEmission directContext baseContext declaration clightContext
        placement.definition info sourceCode identifier clightType)
    (memoryResources :
      let generatedLocal :=
        placement.boxedParameterLocalBindingCertificate
          emission.requireFunction_eq emission.active emission.value_eq
          emission.boxed emission.emit_eq emission.identifier_eq
          emission.ofType_eq
      GeneratedBoxedArgumentMemoryResources model clightContext
        generatedLocal entryLocals arrayBlock arrayOffset
        [.label placement.entryLabel
          (Clight.Statement.sourceSeq
            (placement.clightCodeBefore ++
              .label label
                  (Clight.Statement.sourceSeq
                    generated.labelBodyStatements) ::
                placement.clightCodeAfter))]
        declaration.params.toList.zipIdx placement.surfaceOuterBefore
        placement.clightOuterBefore entryMemory outerMemory) :
    let generatedLocal :=
      placement.boxedParameterLocalBindingCertificate
        emission.requireFunction_eq emission.active emission.value_eq
        emission.boxed emission.emit_eq emission.identifier_eq
        emission.ofType_eq
    GeneratedBoxedArgumentExecutionResources directContext model
      clightContext generatedLocal functionEntry lowered.function
      continuation entryLocals entryTemps arrayBlock arrayOffset
      [.label placement.entryLabel
        (Clight.Statement.sourceSeq
          (placement.clightCodeBefore ++
            .label label
                (Clight.Statement.sourceSeq
                  generated.labelBodyStatements) ::
              placement.clightCodeAfter))]
      declaration.params.toList.zipIdx placement.surfaceOuterBefore
      placement.parameterState placement.clightOuterBefore
      placement.codeInitialState entryMemory outerMemory := by
  exact
    memoryResources.executionResources
      (BoxedEntryEmission.storeLowering (placement := placement) emission)

end StoreLowering

/--
The memory premises of a boxed entry whose `_args` local has type `clightType`, whose entry
locals are `entryLocals` and whose incoming argument is `argument`, in one of two forms:
`store`, the assignment separation of `model`, injective blocks of `entryLocals`, and the
readback and the cast of `argument` at `clightType`; or `pointer`, the pointer-memory laws of
`model` and the injectivity of the local blocks of every `function_entry1` under `allocator`.
At `Concrete.clightModel` the `pointer` form holds with the `pointerMemory` and
`entryLocalBlocksInjective` fields of `Concrete.Laws.boxedEntry`.
-/
inductive BoxedArgumentMemoryLaws
    (model : ClightSemantics.Model)
    (allocator : ClightSemantics.LocalAllocator model)
    (entryLocals : ClightSemantics.LocalEnvironment model)
    (clightType : Clight.CType)
    (argument : model.Value) : Prop
  /-- Assignment separation, injective entry-local blocks, and readback and cast of the
  argument at `clightType`. -/
  | store
      (separation : ClightSemantics.AssignmentSeparation model)
      (blocksInjective : entryLocals.BlocksInjective)
      (argumentReadback : ClightSemantics.AssignmentReadback model clightType argument)
      (argumentCastedValue : ClightSemantics.CastedValue model clightType argument)
  /-- The pointer-memory laws and injective local blocks of every `function_entry1`. -/
  | pointer
      (pointerMemoryLaws : ClightSemantics.PointerMemoryLaws model)
      (entryBlocksInjective :
        ClightSemantics.FunctionEntry1LocalBlocksInjective model allocator)

/--
A real boxed `emitFunctionDefinition` result, one CompCert
`function_entry1` derivation, the store-only memory thread and either form of
`BoxedArgumentMemoryLaws` determine the complete generated boxed-argument
execution resources. The singleton `_args` parameter, its incoming pointer
value, and every checked declaration shape are all recovered from compiler
facts.
-/
theorem GeneratedBoxedArgumentStoreResources.emittedExecutionResources
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {basicInitialLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {bodyContinuation :
      ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {target : Lean.Compiler.LCNF.FunDecl .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      SemanticBridge.BasicBlockSimulation resultRelation directContext
        clightContext basicInitialLoweringState functionEntry
        lowered.function bodyContinuation targetLocals targetTemps
        targetMemory sourceJoins sourceState target.value sourceResult
        bodyTail}
    {generated :
      SemanticBridge.GeneratedCodeBodySimulation simulation}
    {label : Clight.Ident}
    {placement :
      SemanticBridge.GeneratedFunctionJoinPlacement generated label}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {callMemory entryMemory outerMemory : model.Memory}
    {arguments : List model.Value}
    {allocator : ClightSemantics.LocalAllocator model}
    {baseContext : Direct.Context}
    {declaration : Lean.Compiler.LCNF.Decl .impure}
    {info : Direct.FunctionInfo}
    {sourceCode : Lean.Compiler.LCNF.Code .impure}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    (sourceIdentifiersInjective :
      clightContext.SourceIdentifiersInjective)
    (memoryLaws :
      BoxedArgumentMemoryLaws model allocator entryLocals clightType
        (model.pointerValue arrayBlock arrayOffset))
    (emission :
      BoxedEntryEmission directContext baseContext declaration clightContext
        placement.definition info sourceCode identifier clightType)
    (entry :
      ClightSemantics.FunctionEntry1 model allocator lowered.function
        arguments callMemory entryLocals entryTemps entryMemory)
    (arguments_eq :
      arguments =
        [model.pointerValue arrayBlock arrayOffset])
    (resources :
      let generatedLocal :=
        placement.boxedParameterLocalBindingCertificate
          emission.requireFunction_eq emission.active emission.value_eq
          emission.boxed emission.emit_eq emission.identifier_eq
          emission.ofType_eq
      GeneratedBoxedArgumentStoreResources model clightContext
        generatedLocal entryLocals arrayBlock arrayOffset
        [.label placement.entryLabel
          (Clight.Statement.sourceSeq
            (placement.clightCodeBefore ++
              .label label
                  (Clight.Statement.sourceSeq
                    generated.labelBodyStatements) ::
                placement.clightCodeAfter))]
        declaration.params.toList.zipIdx placement.surfaceOuterBefore
        placement.clightOuterBefore entryMemory outerMemory) :
    let generatedLocal :=
      placement.boxedParameterLocalBindingCertificate
        emission.requireFunction_eq emission.active emission.value_eq
        emission.boxed emission.emit_eq emission.identifier_eq
        emission.ofType_eq
    GeneratedBoxedArgumentExecutionResources directContext model
      clightContext generatedLocal functionEntry lowered.function
      continuation entryLocals entryTemps arrayBlock arrayOffset
      [.label placement.entryLabel
        (Clight.Statement.sourceSeq
          (placement.clightCodeBefore ++
            .label label
                (Clight.Statement.sourceSeq
                  generated.labelBodyStatements) ::
              placement.clightCodeAfter))]
      declaration.params.toList.zipIdx placement.surfaceOuterBefore
      placement.parameterState placement.clightOuterBefore
      placement.codeInitialState entryMemory outerMemory := by
  have storeLowering := BoxedEntryEmission.storeLowering (placement := placement) emission
  obtain ⟨⟨_, hinfo, hactive, hvalue, hemission⟩, hboxed,
    hidentifier, htype⟩ := emission
  let generatedLocal :=
    placement.boxedParameterLocalBindingCertificate
      hinfo hactive hvalue hboxed hemission hidentifier htype
  have generatedBinding :
      generatedLocal.binding = {
        sourceName := "_args"
        identifier := identifier
        type := clightType
        kind := .variable
      } := by
    rfl
  have generatedArgumentIdentifier :
      clightContext.identifier "_args" =
        some generatedLocal.binding.identifier := by
    rw [generatedBinding]
    exact hidentifier
  cases memoryLaws with
  | store separation blocksInjective argumentReadback argumentCastedValue =>
    have generatedArgumentCastedValue :
        ClightSemantics.CastedValue model generatedLocal.binding.type
          (model.pointerValue arrayBlock arrayOffset) := by
      rw [generatedBinding]
      exact argumentCastedValue
    have argumentCertificate :
        SemanticBridge.GeneratedLocalValueCertificate model generatedLocal
          entryLocals entryMemory
          (model.pointerValue arrayBlock arrayOffset) :=
      placement.boxedParameterValueCertificate
        hinfo hactive hvalue hboxed hemission hidentifier htype entry
        arguments_eq separation blocksInjective argumentReadback
        (argumentCastedValue.cast entryMemory)
    exact
      (resources.memoryResources sourceIdentifiersInjective
        generatedArgumentIdentifier separation blocksInjective
        generatedArgumentCastedValue storeLowering argumentCertificate).executionResources
        storeLowering
  | pointer pointerMemoryLaws entryBlocksInjective =>
    have parametersEq :
        lowered.function.parameters =
          [(generatedLocal.binding.identifier,
            generatedLocal.binding.type)] := by
      rw [generatedBinding]
      exact
        placement.boxedFunctionParameters
          hinfo hactive hvalue hboxed hemission hidentifier htype
    exact
      (resources.memoryResourcesOfSingletonFunctionEntry
        sourceIdentifiersInjective generatedArgumentIdentifier
        pointerMemoryLaws entryBlocksInjective entry parametersEq
        arguments_eq storeLowering).executionResources storeLowering

universe u

end CertiLean.EmitC.RuntimeRefinement

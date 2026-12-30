/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Block.Bindings
public import CertiLean.ToClight.Literal

/-!
# CompCert laws for boxed function entry

The CompCert facts behind the generated boxed-argument loads `_args[index]`.
`CompCertGeneratedPointerAdditionLaws` isolates the pointer-plus-signed-integer branch
of `Cop.sem_add`, and `CompCertLp64GeneratedPointerAdditionLaws` gives the two LP64
equations for the signed-`int` and signed-`long` literals the emitter selects, which
cover every index it can place. `CompCertV318BoxedEntryLaws` bundles the complete law
package of the boxed entry, from which store preservation and the literal casts follow.
`FunctionEmission` bundles the emitter facts of one function declaration that the entry
theorems take, and `BoxedEntryEmission` extends it with the facts of a boxed declaration.
`BoxedArgumentEntry` is the Clight1 entry of a boxed function, and
`BoxedDeclarationEntry` bundles these with the target and identifier facts that the
whole-declaration execution theorems take.

Static facts about the lowered declarations come next: the index expression is the
emitted literal constant and evaluates without further premises, `_args` lowers to
`lean_object **` with the element type of every load, and no destination is `_args`
itself. The definitions from `consParameterStoreWithEmittedIndex` to
`consGeneratedParameterStore` prepend one boxed-argument store, deriving the index
evaluation, pointer addition, canonical cast and statement lowering from these facts.
-/

@[expose] public section

namespace CertiLean.EmitC.RuntimeRefinement

open CertiLean.CompCert.V318

open CertiLean.EmitC

/--
The `Cop.sem_add` law used by generated boxed-argument loads. This is the exact
pointer-plus-signed-integer branch of CompCert 3.18, isolated as a named
property.
-/
structure CompCertGeneratedPointerAdditionLaws
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context) : Prop where
  pointer_add_emitted_nat :
    ∀ (memory : model.Memory) (block : model.Block)
      (arrayOffset : model.Offset) (elementType : Clight.CType)
      (index : Nat),
      EmittedNatLiteralSupported clightContext index →
      model.binary .add
          (model.pointerValue block arrayOffset)
          (ToClight.pointerType elementType)
          (emittedNatLiteralValue model clightContext index)
          (emittedNatLiteralClightExpr clightContext index).typeOf
          memory =
        some
          (model.pointerValue block
            (boxedArgumentElementOffset model elementType arrayOffset index))

/--
The two LP64 pointer-addition equations exposed directly by CompCert 3.18.
They correspond to the signed-`int` and signed-`long` literal forms selected
by natural-literal emission.

Unlike `CompCertGeneratedPointerAdditionLaws`, these fields do not mention
the derived emitted-literal helpers: their statements are `Cop.sem_add`
reductions themselves.
-/
structure CompCertLp64GeneratedPointerAdditionLaws
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context) : Prop where
  target_eq :
    clightContext.target = Surface.TargetModel.lp64
  intLiteral :
    ∀ (memory : model.Memory) (block : model.Block)
      (arrayOffset : model.Offset) (elementType : Clight.CType)
      (index : Nat),
      index < 2 ^ 31 →
      model.binary .add
          (model.pointerValue block arrayOffset)
          (ToClight.pointerType elementType)
          (model.intValue (UInt32.ofNat index))
          (ToClight.intType .signed)
          memory =
        some
          (model.pointerValue block
            (boxedArgumentElementOffset model elementType arrayOffset index))
  longLiteral :
    ∀ (memory : model.Memory) (block : model.Block)
      (arrayOffset : model.Offset) (elementType : Clight.CType)
      (index : Nat),
      index < 2 ^ 63 →
      model.binary .add
          (model.pointerValue block arrayOffset)
          (ToClight.pointerType elementType)
          (model.longValue (UInt64.ofNat index))
          (.long .signed Clight.noAttr)
          memory =
        some
          (model.pointerValue block
            (boxedArgumentElementOffset model elementType arrayOffset index))

/--
The exact LP64 CompCert equations cover every natural literal that the real
emitter can successfully place in a boxed-argument subscript.
-/
theorem CompCertLp64GeneratedPointerAdditionLaws.toGeneratedPointerAdditionLaws
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (laws :
      CompCertLp64GeneratedPointerAdditionLaws model clightContext) :
    CompCertGeneratedPointerAdditionLaws model clightContext where
  pointer_add_emitted_nat := by
    intro memory block arrayOffset elementType index supported
    have fit :
        index < 2 ^ 63 :=
      emittedNatLiteralSupported_lp64_lt clightContext index
        laws.target_eq supported
    have expressionShape :=
      emittedNatLiteralClightExpr_lp64 clightContext index
        laws.target_eq fit
    have valueShape :=
      emittedNatLiteralValue_lp64 model clightContext index
        laws.target_eq fit
    by_cases intFit : index < 2 ^ 31
    · simpa [expressionShape, valueShape, intFit, Clight.Expr.typeOf] using
        laws.intLiteral memory block arrayOffset elementType index intFit
    · simpa [expressionShape, valueShape, intFit, Clight.Expr.typeOf] using
        laws.longLiteral memory block arrayOffset elementType index fit

/--
The complete CompCert 3.18 law package used by the boxed entry.

Its fields are exactly the independently checked general assignment,
function-classification, LP64 pointer-addition, scalar-assignment,
pointer-memory, and `function_entry1` facts. The strongest generated-C
execution theorem consumes this single package rather than exposing the
individual transport facts as unrelated premises.
-/
structure CompCertV318BoxedEntryLaws
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (allocator : ClightSemantics.LocalAllocator model) : Prop where
  assignmentSeparation :
    ClightSemantics.AssignmentSeparation model
  castIdempotence :
    ClightSemantics.CastIdempotenceLaws model
  classifyFunctionType :
    ∀ argumentTypes resultType convention,
      model.classifyFunction
          (.function argumentTypes resultType convention) =
        some (argumentTypes, resultType, convention)
  pointerAddition :
    CompCertLp64GeneratedPointerAdditionLaws model clightContext
  generatedNatCasts :
    CompCertLp64GeneratedNatCastLaws model
  byValueAssignment :
    ClightSemantics.ByValueAssignmentLaws model
  pointerMemory :
    ClightSemantics.PointerMemoryLaws model
  entryMemory :
    ClightSemantics.FunctionEntry1MemoryLaws model allocator
  entryLocalBlocksInjective :
    ClightSemantics.FunctionEntry1LocalBlocksInjective model allocator
  entryPointerLocalStoresAvailable :
    ClightSemantics.FunctionEntry1PointerLocalStoresAvailable
      model allocator
  entryPreexistingBlockDistinctFromLocals :
    ClightSemantics.FunctionEntry1PreexistingBlockDistinctFromLocals
      model allocator

/--
The emitter facts of one function declaration that the entry theorems use.
`directContext` is `baseContext` entered at `declaration`; `baseContext`
records `info` for the declaration, which is neither an `[init]` declaration
nor a simple ground value; the body is `code`; and `emitFunctionDefinition`
produces `definition`. Every field is a fact about a successful emission, not
about execution.
-/
structure FunctionEmission
    (directContext baseContext : Direct.Context)
    (declaration : Lean.Compiler.LCNF.Decl .impure)
    (definition : Surface.FunctionDefinition)
    (info : Direct.FunctionInfo)
    (code : Lean.Compiler.LCNF.Code .impure) : Prop where
  /-- `directContext` is `baseContext` entered at `declaration`. -/
  context_eq :
    directContext = {
      baseContext with
      currentFunction := declaration.name
      currentParameters := declaration.params
    }
  /-- `baseContext` records `info` for the declaration. -/
  requireFunction_eq :
    Direct.requireFunction baseContext declaration.name = .ok info
  /-- The declaration is neither an `[init]` declaration nor a simple ground
  value, so it is emitted as a function. -/
  active :
    ¬(info.hasInitAttribute || info.declarationMode = .simpleGround)
  /-- The body of the declaration is `code`. -/
  value_eq : declaration.value = .code code
  /-- The emitter produces `definition` for the declaration. -/
  emit_eq :
    Direct.emitFunctionDefinition baseContext declaration =
      .ok (some definition)

/--
The emitter facts of one boxed function declaration, as the boxed-entry
execution theorems use them: a `FunctionEmission` of `declaration` with
definition `definition`, info `info` and body `code`, where the declaration
has more parameters than `closureMaxArgs` and a boxed name, so Lean emits it
with the single parameter `lean_object ** _args`, and `clightContext` gives
`_args` the identifier `identifier` and the type `clightType`. Every field is a
fact about a successful emission, not about execution.
-/
structure BoxedEntryEmission
    (directContext baseContext : Direct.Context)
    (declaration : Lean.Compiler.LCNF.Decl .impure)
    (clightContext : ToClight.Context)
    (definition : Surface.FunctionDefinition)
    (info : Direct.FunctionInfo)
    (code : Lean.Compiler.LCNF.Code .impure)
    (identifier : Clight.Ident)
    (clightType : Clight.CType) : Prop
    extends FunctionEmission directContext baseContext declaration definition
      info code where
  /-- The declaration has more parameters than `closureMaxArgs` and a boxed
  name, so its parameters arrive in the array `_args`. -/
  boxed :
    baseContext.closureMaxArgs < declaration.params.size ∧
      info.boxedName = true
  /-- The Clight identifier of `_args`. -/
  identifier_eq :
    clightContext.identifier "_args" = some identifier
  /-- The Clight type of `lean_object **`. -/
  ofType_eq :
    ToClight.ofType clightContext (.pointer .leanObjectPointer) =
      .ok clightType

/--
The entry of a boxed function, as the boxed-entry execution theorems use it:
`functionEntry` is the Clight1 entry relation of `model` with `allocator`,
`function` is entered with `arguments` from `callMemory`, giving the local and
temporary environments `entryLocals` and `entryTemps` and the memory
`entryMemory`, and `arguments` is the single pointer to the argument array at
`arrayBlock` and `arrayOffset`.
-/
structure BoxedArgumentEntry
    (model : ClightSemantics.Model)
    (allocator : ClightSemantics.LocalAllocator model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (arguments : List model.Value)
    (arrayBlock : model.Block)
    (arrayOffset : model.Offset)
    (callMemory : model.Memory)
    (entryLocals : ClightSemantics.LocalEnvironment model)
    (entryTemps : ClightSemantics.TempEnvironment model)
    (entryMemory : model.Memory) : Prop where
  /-- `functionEntry` is the Clight1 entry relation. -/
  functionEntry_eq :
    functionEntry = ClightSemantics.functionEntry1 model allocator
  /-- The function is entered from `callMemory` with `arguments`. -/
  entry :
    ClightSemantics.FunctionEntry1 model allocator function arguments
      callMemory entryLocals entryTemps entryMemory
  /-- The arguments are the single pointer to the argument array. -/
  arguments_eq :
    arguments = [model.pointerValue arrayBlock arrayOffset]

/--
The facts about one boxed declaration and its entry that the whole-declaration
execution theorems take: `directContext` and `clightContext` agree on the C
target, whose `long` and `long long` widths CompCert 3.18 represents;
`clightContext` maps distinct source names to distinct Clight identifiers;
`model` and `allocator` satisfy the CompCert 3.18 boxed-entry laws;
`declaration` is emitted as the boxed definition `definition` with info `info`
and body `code`; `function` is entered from `callMemory` by `functionEntry1`
with the single pointer to the argument array at `arrayBlock` and
`arrayOffset`; and `arrayBlock` is a valid block of `callMemory`. The contents
of the array and the execution of the body are not part of it.
-/
structure BoxedDeclarationEntry
    (model : ClightSemantics.Model)
    (allocator : ClightSemantics.LocalAllocator model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (directContext baseContext : Direct.Context)
    (declaration : Lean.Compiler.LCNF.Decl .impure)
    (clightContext : ToClight.Context)
    (definition : Surface.FunctionDefinition)
    (info : Direct.FunctionInfo)
    (code : Lean.Compiler.LCNF.Code .impure)
    (identifier : Clight.Ident)
    (clightType : Clight.CType)
    (function : Clight.Function)
    (arguments : List model.Value)
    (arrayBlock : model.Block)
    (arrayOffset : model.Offset)
    (callMemory : model.Memory)
    (entryLocals : ClightSemantics.LocalEnvironment model)
    (entryTemps : ClightSemantics.TempEnvironment model)
    (entryMemory : model.Memory) : Prop where
  /-- The emitter and the Clight lowering use the same supported C target. -/
  compatibility :
    NatLiteralTargetCompatibility directContext clightContext
  /-- Distinct source names have distinct Clight identifiers. -/
  sourceIdentifiersInjective :
    clightContext.SourceIdentifiersInjective
  /-- The CompCert 3.18 laws of the boxed entry. -/
  compCertLaws :
    CompCertV318BoxedEntryLaws model clightContext allocator
  /-- The emitter facts of the boxed declaration. -/
  emission :
    BoxedEntryEmission directContext baseContext declaration clightContext
      definition info code identifier clightType
  /-- The Clight1 entry of `function` with the pointer to the array. -/
  entered :
    BoxedArgumentEntry model allocator functionEntry function arguments
      arrayBlock arrayOffset callMemory entryLocals entryTemps entryMemory
  /-- The argument array is a valid block of the memory at the call. -/
  arrayBlockValid :
    model.validBlock callMemory arrayBlock

/--
The index expression inside an actual lowered boxed-argument declaration is
the exact Clight constant selected by natural-literal emission.
-/
theorem boxedArgumentEntry_indexExpression_eq
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    {entry : Lean.Compiler.LCNF.Param .impure × Nat}
    {surfaceStatement : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightLeft argumentExpression indexExpression : Clight.Expr}
    {pointerType elementType : Clight.CType}
    (lowering :
      SemanticBridge.BoxedArgumentEntryLowering directContext clightContext
        entry surfaceStatement initialState finalState
        (.sequence .skip
          (.assign clightLeft
            (.dereference
              (.binary .add argumentExpression indexExpression pointerType)
              elementType)))) :
    indexExpression =
      emittedNatLiteralClightExpr clightContext entry.2 := by
  obtain
    ⟨_parameter, _index, _literalType, _clightLeft, _clightRight,
      _entryEq, _surfaceEq, emission, statementLowering, _statementEq⟩ :=
    lowering
  obtain
    ⟨emittedParameter, emittedIndex, emittedLiteralType,
      emittedEntryEq, literalEmission, emittedSurfaceEq, _noSetup⟩ :=
    SemanticBridge.emitBoxedArgumentEntry_noSetup clightContext emission
  obtain
    ⟨shapeParameter, shapeIndex, shapeLiteralType,
      _destinationIdentifier, _identifierState, _addedState,
      _argumentBinding, shapeIndexExpression, _shapeElementType,
      shapeEntryEq, shapeSurfaceEq, _identifierResolution,
      _destinationInsertion, _argumentResolution, indexLowering,
      _elementLowering, _finalStateEq, shapeStatementEq⟩ :=
    SemanticBridge.lower_emitBoxedArgumentEntry_storeShape
      emission statementLowering
  have emittedIndexEq :
      emittedIndex = shapeIndex := by
    exact
      (congrArg Prod.snd emittedEntryEq).symm.trans
        (congrArg Prod.snd shapeEntryEq)
  have literalTypeEq :
      emittedLiteralType = shapeLiteralType := by
    have declarationEq :=
      emittedSurfaceEq.symm.trans shapeSurfaceEq
    have extracted :=
      congrArg
        (fun statement =>
          match statement with
          | .declare _ _ _
              (some (.expression
                (.subscript _ (.integer _ _ type) _))) =>
              some type
          | _ => none)
        declarationEq
    simpa using extracted
  have literalEmission' :
      Direct.natLiteral directContext shapeIndex =
        .ok (.integer shapeIndex .none shapeLiteralType) := by
    simpa [emittedIndexEq, literalTypeEq] using literalEmission
  have indexExpressionEq :
      indexExpression = shapeIndexExpression := by
    have extracted :=
      congrArg
        (fun statement =>
          match statement with
          | .sequence .skip
              (.assign _
                (.dereference
                  (.binary .add _ index _) _)) =>
              some index
          | _ => none)
        shapeStatementEq
    simpa using extracted
  have shapeIndexEq :
      entry.2 = shapeIndex :=
    congrArg Prod.snd shapeEntryEq
  calc
    indexExpression = shapeIndexExpression := indexExpressionEq
    _ =
        emittedNatLiteralClightExpr clightContext shapeIndex :=
      loweredEmittedNatLiteral_eq compatibility initialState
        literalEmission' indexLowering
    _ =
        emittedNatLiteralClightExpr clightContext entry.2 := by
      rw [shapeIndexEq]

/--
The element type in the exact generated Clight `_args[index]` expression is
the checked lowering of Lean's emitted `lean_object *` type.
-/
theorem boxedArgumentEntry_elementType
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {entry : Lean.Compiler.LCNF.Param .impure × Nat}
    {surfaceStatement : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightLeft argumentExpression indexExpression : Clight.Expr}
    {pointerType elementType : Clight.CType}
    (lowering :
      SemanticBridge.BoxedArgumentEntryLowering directContext clightContext
        entry surfaceStatement initialState finalState
        (.sequence .skip
          (.assign clightLeft
            (.dereference
              (.binary .add argumentExpression indexExpression pointerType)
              elementType)))) :
    ToClight.ofType clightContext .leanObjectPointer =
      .ok elementType := by
  obtain
    ⟨_parameter, _index, _literalType, _clightLeft, _clightRight,
      _entryEq, _surfaceEq, emission, statementLowering, _statementEq⟩ :=
    lowering
  obtain
    ⟨_shapeParameter, _shapeIndex, _shapeLiteralType,
      _destinationIdentifier, _identifierState, _addedState,
      _argumentBinding, _shapeIndexExpression, shapeElementType,
      _shapeEntryEq, _shapeSurfaceEq, _identifierResolution,
      _destinationInsertion, _argumentResolution, _indexLowering,
      shapeElementLowering, _finalStateEq, shapeStatementEq⟩ :=
    SemanticBridge.lower_emitBoxedArgumentEntry_storeShape
      emission statementLowering
  have elementTypeEq :
      elementType = shapeElementType := by
    have extracted :=
      congrArg
        (fun statement =>
          match statement with
          | .sequence .skip
              (.assign _
                (.dereference _ type)) =>
              some type
          | _ => none)
        shapeStatementEq
    simpa using extracted
  simpa [elementTypeEq] using shapeElementLowering

/--
The `_args` parameter always lowers to `lean_object **`,
independently of the number of boxed arguments subsequently unpacked.
-/
theorem boxedArgumentsBindingType
    {clightContext : ToClight.Context}
    {bindingLoweringState : ToClight.State}
    {generatedLocal :
      SemanticBridge.GeneratedLocalBindingCertificate clightContext
        bindingLoweringState (.pointer .leanObjectPointer) "_args"} :
    generatedLocal.binding.type =
      ToClight.pointerType
        (ToClight.pointerType clightContext.leanObjectType) := by
  have argumentLowering := generatedLocal.typeTranslation
  have canonicalArgumentLowering :
      ToClight.ofType clightContext
          (.pointer .leanObjectPointer) =
        .ok
          (ToClight.pointerType
            (ToClight.pointerType clightContext.leanObjectType)) := by
    simp [Surface.CType.leanObjectPointer, ToClight.ofType,
      ToClight.pointerType, Bind.bind, Pure.pure, Except.bind,
      Except.pure]
  exact
    Except.ok.inj
      (argumentLowering.symm.trans canonicalArgumentLowering)

/--
The shared `_args` local produced for a boxed function has the pointer-to-
element Clight type used by every generated `_args[index]` load.
-/
theorem boxedArgumentBindingType
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {bindingLoweringState : ToClight.State}
    {generatedLocal :
      SemanticBridge.GeneratedLocalBindingCertificate clightContext
        bindingLoweringState (.pointer .leanObjectPointer) "_args"}
    {entry : Lean.Compiler.LCNF.Param .impure × Nat}
    {surfaceStatement : Surface.Statement}
    {initialState finalState : ToClight.State}
    {destinationIdentifier : Clight.Ident}
    {indexExpression : Clight.Expr}
    {elementType : Clight.CType}
    (lowering :
      SemanticBridge.BoxedArgumentEntryLowering directContext clightContext
        entry surfaceStatement initialState finalState
        (.sequence .skip
          (.assign
            (.variable destinationIdentifier elementType)
            (.dereference
              (.binary .add
                (ToClight.decayArray
                  (ToClight.localExpr generatedLocal.binding))
                indexExpression
                (ToClight.pointerType elementType))
              elementType)))) :
    generatedLocal.binding.type =
      ToClight.pointerType elementType := by
  have elementLowering :=
    boxedArgumentEntry_elementType lowering
  have argumentLowering := generatedLocal.typeTranslation
  have canonicalElementLowering :
      ToClight.ofType clightContext .leanObjectPointer =
        .ok (ToClight.pointerType clightContext.leanObjectType) := by
    simp [Surface.CType.leanObjectPointer, ToClight.ofType,
      ToClight.pointerType, Bind.bind, Pure.pure, Except.bind,
      Except.pure]
  have elementTypeEq :
      elementType =
        ToClight.pointerType clightContext.leanObjectType :=
    Except.ok.inj
      (elementLowering.symm.trans canonicalElementLowering)
  have canonicalArgumentLowering :
      ToClight.ofType clightContext
          (.pointer .leanObjectPointer) =
        .ok
          (ToClight.pointerType
            (ToClight.pointerType clightContext.leanObjectType)) := by
    simp [Surface.CType.leanObjectPointer, ToClight.ofType,
      ToClight.pointerType, Bind.bind, Pure.pure, Except.bind,
      Except.pure]
  have bindingTypeEq :
      generatedLocal.binding.type =
        ToClight.pointerType
          (ToClight.pointerType clightContext.leanObjectType) :=
    boxedArgumentsBindingType
  simpa [elementTypeEq] using bindingTypeEq

/-- The destination of the generated assignment is the identifier resolved
from the binder of the parameter, at its corresponding argument index. -/
theorem boxedArgumentEntry_destinationIdentifier
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {bindingLoweringState initialState finalState : ToClight.State}
    {generatedLocal :
      SemanticBridge.GeneratedLocalBindingCertificate clightContext
        bindingLoweringState (.pointer .leanObjectPointer) "_args"}
    {entry : Lean.Compiler.LCNF.Param .impure × Nat}
    {surfaceStatement : Surface.Statement}
    {destinationIdentifier : Clight.Ident}
    {indexExpression : Clight.Expr}
    {elementType : Clight.CType}
    (lowering :
      SemanticBridge.BoxedArgumentEntryLowering directContext clightContext
        entry surfaceStatement initialState finalState
        (.sequence .skip
          (.assign
            (.variable destinationIdentifier elementType)
            (.dereference
              (.binary .add
                (ToClight.decayArray
                  (ToClight.localExpr generatedLocal.binding))
                indexExpression
                (ToClight.pointerType elementType))
              elementType)))) :
    clightContext.identifier (Direct.binderName entry.1.binderName) =
      some destinationIdentifier := by
  obtain
    ⟨_parameter, _index, _literalType, _clightLeft, _clightRight,
      _entryEq, _surfaceEq, emission, statementLowering, _statementEq⟩ :=
    lowering
  obtain
    ⟨parameter, _index, _literalType, loweredDestinationIdentifier,
      _identifierState, _addedState, _argumentBinding,
      _loweredIndexExpression, _loweredElementType,
      entryEq, _surfaceEq, identifierResolution,
      _destinationInsertion, _argumentResolution, _indexLowering,
      _elementLowering, _finalStateEq, statementShape⟩ :=
    SemanticBridge.lower_emitBoxedArgumentEntry_storeShape
      emission statementLowering
  have destinationIdentifier_eq :
      destinationIdentifier = loweredDestinationIdentifier := by
    have extracted :=
      congrArg
        (fun statement =>
          match statement with
          | .sequence .skip
              (.assign (.variable identifier _) _) =>
              some identifier
          | _ => none)
        statementShape
    exact Option.some.inj extracted
  rw [destinationIdentifier_eq, entryEq]
  exact (ToClight.resolveIdentifier_success identifierResolution).1

/--
The destination of a generated boxed-argument declaration cannot be the
shared `_args` parameter. The proof recovers the destination's source name
and Clight atom from the real declaration lowering.
-/
theorem boxedArgumentEntry_destinationIdentifier_ne
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {bindingLoweringState initialState finalState : ToClight.State}
    {generatedLocal :
      SemanticBridge.GeneratedLocalBindingCertificate clightContext
        bindingLoweringState (.pointer .leanObjectPointer) "_args"}
    {entry : Lean.Compiler.LCNF.Param .impure × Nat}
    {surfaceStatement : Surface.Statement}
    {destinationIdentifier : Clight.Ident}
    {indexExpression : Clight.Expr}
    {elementType : Clight.CType}
    (sourceIdentifiersInjective :
      clightContext.SourceIdentifiersInjective)
    (argumentIdentifier :
      clightContext.identifier "_args" =
        some generatedLocal.binding.identifier)
    (lowering :
      SemanticBridge.BoxedArgumentEntryLowering directContext clightContext
        entry surfaceStatement initialState finalState
        (.sequence .skip
          (.assign
            (.variable destinationIdentifier elementType)
            (.dereference
              (.binary .add
                (ToClight.decayArray
                  (ToClight.localExpr generatedLocal.binding))
                indexExpression
                (ToClight.pointerType elementType))
              elementType)))) :
    destinationIdentifier ≠ generatedLocal.binding.identifier := by
  exact ToClight.Context.SourceIdentifiersInjective.identifiers_ne
    sourceIdentifiersInjective (Direct.binderName_ne_boxedArguments entry.1.binderName)
    (boxedArgumentEntry_destinationIdentifier lowering) argumentIdentifier

/--
The generated index in a lowered boxed-argument declaration evaluates without
an additional semantic premise.
-/
theorem evalBoxedArgumentEntryIndex
    {directContext : Direct.Context}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    {entry : Lean.Compiler.LCNF.Param .impure × Nat}
    {surfaceStatement : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightLeft argumentExpression indexExpression : Clight.Expr}
    {pointerType elementType : Clight.CType}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (lowering :
      SemanticBridge.BoxedArgumentEntryLowering directContext clightContext
        entry surfaceStatement initialState finalState
        (.sequence .skip
          (.assign clightLeft
            (.dereference
              (.binary .add argumentExpression indexExpression pointerType)
              elementType)))) :
    ClightSemantics.EvalExpr model locals temps memory indexExpression
      (emittedNatLiteralValue model clightContext entry.2) := by
  rw [boxedArgumentEntry_indexExpression_eq compatibility lowering]
  exact
    evalEmittedNatLiteral model clightContext locals temps memory entry.2

/--
The named CompCert operator law discharges pointer addition for the exact index
expression recovered from one generated boxed declaration.
-/
theorem CompCertGeneratedPointerAdditionLaws.boxedArgumentEntry
    {directContext : Direct.Context}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (laws :
      CompCertGeneratedPointerAdditionLaws model clightContext)
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    {entry : Lean.Compiler.LCNF.Param .impure × Nat}
    {surfaceStatement : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightLeft argumentExpression indexExpression : Clight.Expr}
    {pointerType elementType : Clight.CType}
    {memory : model.Memory}
    {arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    (lowering :
      SemanticBridge.BoxedArgumentEntryLowering directContext clightContext
        entry surfaceStatement initialState finalState
        (.sequence .skip
          (.assign clightLeft
            (.dereference
              (.binary .add argumentExpression indexExpression pointerType)
              elementType)))) :
    model.binary .add
        (model.pointerValue arrayBlock arrayOffset)
        (ToClight.pointerType elementType)
        (emittedNatLiteralValue model clightContext entry.2)
        indexExpression.typeOf memory =
      some
        (model.pointerValue arrayBlock
          (boxedArgumentElementOffset model elementType arrayOffset
            entry.2)) := by
  rw [boxedArgumentEntry_indexExpression_eq compatibility lowering]
  exact laws.pointer_add_emitted_nat memory arrayBlock arrayOffset
    elementType entry.2
    (boxedArgumentEntry_natLiteralSupported compatibility lowering)

/--
Prepend one boxed-argument store while deriving the generated
numeric-index evaluation from emission and checked lowering.
-/
def consParameterStoreWithEmittedIndex
    {directContext : Direct.Context}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState middleLoweringState
      finalLoweringState bindingLoweringState : ToClight.State}
    {surfaceType : Surface.CType}
    {name : String}
    {generatedLocal :
      SemanticBridge.GeneratedLocalBindingCertificate clightContext
        bindingLoweringState surfaceType name}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory middleMemory finalMemory : model.Memory}
    {entry : Lean.Compiler.LCNF.Param .impure × Nat}
    {entries : List (Lean.Compiler.LCNF.Param .impure × Nat)}
    {surfaceStatement : Surface.Statement}
    {surfaceStatements : List Surface.Statement}
    {destinationIdentifier : Clight.Ident}
    {destinationBlock arrayBlock : model.Block}
    {arrayOffset elementOffset : model.Offset}
    {indexExpression : Clight.Expr}
    {elementType : Clight.CType}
    {rightValue converted : model.Value}
    {clightSuffix : List Clight.Statement}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (tail :
      SemanticBridge.BoxedArgumentListExecution directContext model
        clightContext middleLoweringState finalLoweringState
        functionEntry function continuation locals temps
        middleMemory finalMemory entries surfaceStatements clightSuffix)
    (head :
      SemanticBridge.BoxedArgumentEntryLowering directContext clightContext
        entry surfaceStatement initialLoweringState middleLoweringState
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
    (statementLowering :
      (ToClight.lowerStatement clightContext
        surfaceStatement).run initialLoweringState =
        .ok
          (.sequence .skip
            (.assign
              (.variable destinationIdentifier elementType)
              (.dereference
                (.binary .add
                  (ToClight.decayArray
                    (ToClight.localExpr generatedLocal.binding))
                  indexExpression
                  (ToClight.pointerType elementType))
                elementType)),
            middleLoweringState))
    (argumentCertificate :
      SemanticBridge.GeneratedLocalValueCertificate model generatedLocal
        locals initialMemory
        (model.pointerValue arrayBlock arrayOffset))
    (argumentType :
      generatedLocal.binding.type =
        ToClight.pointerType elementType)
    (destinationLookup :
      locals destinationIdentifier =
        some (destinationBlock, elementType))
    (pointerAddition :
      model.binary .add
          (model.pointerValue arrayBlock arrayOffset)
          (ToClight.pointerType elementType)
          (emittedNatLiteralValue model clightContext entry.2)
          indexExpression.typeOf initialMemory =
        some (model.pointerValue arrayBlock elementOffset))
    (elementDereference :
      model.dereference elementType initialMemory arrayBlock
        elementOffset model.fullBitfield rightValue)
    (cast :
      model.cast rightValue elementType elementType initialMemory =
        some converted)
    (assignment :
      model.assign elementType initialMemory destinationBlock
        model.zeroOffset model.fullBitfield converted middleMemory)
    (tailNonempty :
      Clight.Statement.sourceSeq
        (tail.statementPrefix.clightStatements ++ clightSuffix) ≠
          .skip) :
    SemanticBridge.BoxedArgumentListExecution directContext model
      clightContext initialLoweringState finalLoweringState
      functionEntry function continuation locals temps
      initialMemory finalMemory (entry :: entries)
      (surfaceStatement :: surfaceStatements) clightSuffix :=
  SemanticBridge.BoxedArgumentListExecution.consParameterStore
    tail head statementLowering argumentCertificate argumentType
    destinationLookup
    (evalBoxedArgumentEntryIndex compatibility head)
    pointerAddition elementDereference cast assignment tailNonempty

/--
Prepend one boxed-argument store with both the generated index evaluation and
CompCert pointer addition derived from named bridge laws.
-/
def consParameterStoreWithCompCertPointerAddition
    {directContext : Direct.Context}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState middleLoweringState
      finalLoweringState bindingLoweringState : ToClight.State}
    {surfaceType : Surface.CType}
    {name : String}
    {generatedLocal :
      SemanticBridge.GeneratedLocalBindingCertificate clightContext
        bindingLoweringState surfaceType name}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory middleMemory finalMemory : model.Memory}
    {entry : Lean.Compiler.LCNF.Param .impure × Nat}
    {entries : List (Lean.Compiler.LCNF.Param .impure × Nat)}
    {surfaceStatement : Surface.Statement}
    {surfaceStatements : List Surface.Statement}
    {destinationIdentifier : Clight.Ident}
    {destinationBlock arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    {indexExpression : Clight.Expr}
    {elementType : Clight.CType}
    {rightValue converted : model.Value}
    {clightSuffix : List Clight.Statement}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (pointerLaws :
      CompCertGeneratedPointerAdditionLaws model clightContext)
    (tail :
      SemanticBridge.BoxedArgumentListExecution directContext model
        clightContext middleLoweringState finalLoweringState
        functionEntry function continuation locals temps
        middleMemory finalMemory entries surfaceStatements clightSuffix)
    (head :
      SemanticBridge.BoxedArgumentEntryLowering directContext clightContext
        entry surfaceStatement initialLoweringState middleLoweringState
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
    (statementLowering :
      (ToClight.lowerStatement clightContext
        surfaceStatement).run initialLoweringState =
        .ok
          (.sequence .skip
            (.assign
              (.variable destinationIdentifier elementType)
              (.dereference
                (.binary .add
                  (ToClight.decayArray
                    (ToClight.localExpr generatedLocal.binding))
                  indexExpression
                  (ToClight.pointerType elementType))
                elementType)),
            middleLoweringState))
    (argumentCertificate :
      SemanticBridge.GeneratedLocalValueCertificate model generatedLocal
        locals initialMemory
        (model.pointerValue arrayBlock arrayOffset))
    (argumentType :
      generatedLocal.binding.type =
        ToClight.pointerType elementType)
    (destinationLookup :
      locals destinationIdentifier =
        some (destinationBlock, elementType))
    (elementDereference :
      model.dereference elementType initialMemory arrayBlock
        (boxedArgumentElementOffset model elementType arrayOffset entry.2)
        model.fullBitfield rightValue)
    (cast :
      model.cast rightValue elementType elementType initialMemory =
        some converted)
    (assignment :
      model.assign elementType initialMemory destinationBlock
        model.zeroOffset model.fullBitfield converted middleMemory)
    (tailNonempty :
      Clight.Statement.sourceSeq
        (tail.statementPrefix.clightStatements ++ clightSuffix) ≠
          .skip) :
    SemanticBridge.BoxedArgumentListExecution directContext model
      clightContext initialLoweringState finalLoweringState
      functionEntry function continuation locals temps
      initialMemory finalMemory (entry :: entries)
      (surfaceStatement :: surfaceStatements) clightSuffix :=
  consParameterStoreWithEmittedIndex compatibility tail head
    statementLowering argumentCertificate argumentType destinationLookup
    (pointerLaws.boxedArgumentEntry compatibility head)
    elementDereference cast assignment tailNonempty

/--
Prepend one generated boxed-argument store when the loaded element is already
in CompCert's canonical representation for its exact emitted C type. The
same-type cast is then fixed to the loaded value itself.
-/
def consParameterStoreWithCompCertCastedValue
    {directContext : Direct.Context}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState middleLoweringState
      finalLoweringState bindingLoweringState : ToClight.State}
    {surfaceType : Surface.CType}
    {name : String}
    {generatedLocal :
      SemanticBridge.GeneratedLocalBindingCertificate clightContext
        bindingLoweringState surfaceType name}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory middleMemory finalMemory : model.Memory}
    {entry : Lean.Compiler.LCNF.Param .impure × Nat}
    {entries : List (Lean.Compiler.LCNF.Param .impure × Nat)}
    {surfaceStatement : Surface.Statement}
    {surfaceStatements : List Surface.Statement}
    {destinationIdentifier : Clight.Ident}
    {destinationBlock arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    {indexExpression : Clight.Expr}
    {elementType : Clight.CType}
    {rightValue : model.Value}
    {clightSuffix : List Clight.Statement}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (pointerLaws :
      CompCertGeneratedPointerAdditionLaws model clightContext)
    (tail :
      SemanticBridge.BoxedArgumentListExecution directContext model
        clightContext middleLoweringState finalLoweringState
        functionEntry function continuation locals temps
        middleMemory finalMemory entries surfaceStatements clightSuffix)
    (head :
      SemanticBridge.BoxedArgumentEntryLowering directContext clightContext
        entry surfaceStatement initialLoweringState middleLoweringState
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
    (statementLowering :
      (ToClight.lowerStatement clightContext
        surfaceStatement).run initialLoweringState =
        .ok
          (.sequence .skip
            (.assign
              (.variable destinationIdentifier elementType)
              (.dereference
                (.binary .add
                  (ToClight.decayArray
                    (ToClight.localExpr generatedLocal.binding))
                  indexExpression
                  (ToClight.pointerType elementType))
                elementType)),
            middleLoweringState))
    (argumentCertificate :
      SemanticBridge.GeneratedLocalValueCertificate model generatedLocal
        locals initialMemory
        (model.pointerValue arrayBlock arrayOffset))
    (argumentType :
      generatedLocal.binding.type =
        ToClight.pointerType elementType)
    (destinationLookup :
      locals destinationIdentifier =
        some (destinationBlock, elementType))
    (elementDereference :
      model.dereference elementType initialMemory arrayBlock
        (boxedArgumentElementOffset model elementType arrayOffset entry.2)
        model.fullBitfield rightValue)
    (castedValue :
      ClightSemantics.CastedValue model elementType rightValue)
    (assignment :
      model.assign elementType initialMemory destinationBlock
        model.zeroOffset model.fullBitfield rightValue middleMemory)
    (tailNonempty :
      Clight.Statement.sourceSeq
        (tail.statementPrefix.clightStatements ++ clightSuffix) ≠
          .skip) :
    SemanticBridge.BoxedArgumentListExecution directContext model
      clightContext initialLoweringState finalLoweringState
      functionEntry function continuation locals temps
      initialMemory finalMemory (entry :: entries)
      (surfaceStatement :: surfaceStatements) clightSuffix :=
  consParameterStoreWithCompCertPointerAddition compatibility pointerLaws
    tail head statementLowering argumentCertificate argumentType
    destinationLookup elementDereference
    (castedValue.cast initialMemory) assignment tailNonempty

/--
Prepend one store from the `_args` binding. Both the checked
statement-lowering equation and the pointer-to-element type equation are
recovered from the generated entry certificate.
-/
def consGeneratedParameterStore
    {directContext : Direct.Context}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState middleLoweringState
      finalLoweringState bindingLoweringState : ToClight.State}
    {generatedLocal :
      SemanticBridge.GeneratedLocalBindingCertificate clightContext
        bindingLoweringState (.pointer .leanObjectPointer) "_args"}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory middleMemory finalMemory : model.Memory}
    {entry : Lean.Compiler.LCNF.Param .impure × Nat}
    {entries : List (Lean.Compiler.LCNF.Param .impure × Nat)}
    {surfaceStatement : Surface.Statement}
    {surfaceStatements : List Surface.Statement}
    {destinationIdentifier : Clight.Ident}
    {destinationBlock arrayBlock : model.Block}
    {arrayOffset : model.Offset}
    {indexExpression : Clight.Expr}
    {elementType : Clight.CType}
    {rightValue : model.Value}
    {clightSuffix : List Clight.Statement}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (pointerLaws :
      CompCertGeneratedPointerAdditionLaws model clightContext)
    (tail :
      SemanticBridge.BoxedArgumentListExecution directContext model
        clightContext middleLoweringState finalLoweringState
        functionEntry function continuation locals temps
        middleMemory finalMemory entries surfaceStatements clightSuffix)
    (head :
      SemanticBridge.BoxedArgumentEntryLowering directContext clightContext
        entry surfaceStatement initialLoweringState middleLoweringState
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
        (boxedArgumentElementOffset model elementType arrayOffset entry.2)
        model.fullBitfield rightValue)
    (castedValue :
      ClightSemantics.CastedValue model elementType rightValue)
    (assignment :
      model.assign elementType initialMemory destinationBlock
        model.zeroOffset model.fullBitfield rightValue middleMemory)
    (tailNonempty :
      Clight.Statement.sourceSeq
        (tail.statementPrefix.clightStatements ++ clightSuffix) ≠
          .skip) :
    SemanticBridge.BoxedArgumentListExecution directContext model
      clightContext initialLoweringState finalLoweringState
      functionEntry function continuation locals temps
      initialMemory finalMemory (entry :: entries)
      (surfaceStatement :: surfaceStatements) clightSuffix :=
  consParameterStoreWithCompCertCastedValue compatibility pointerLaws
    tail head head.statementLowering argumentCertificate
    (boxedArgumentBindingType head) destinationLookup
    elementDereference castedValue assignment tailNonempty

universe u

end CertiLean.EmitC.RuntimeRefinement

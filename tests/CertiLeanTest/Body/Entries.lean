/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Locals.Declared
import CertiLean.Simulation.Concrete.Main.Inline
import CertiLean.Simulation.Concrete.Call.Framed
import CertiLean.Simulation.Concrete.Heap.Counted
import CertiLean.Simulation.Concrete.Heap.Run

section

/-!
# The retired restrictions of the declared-local providers

`DeclaredJoinParameterLocals` (`Simulation/Lexical/History.lean`) and `DeclaredLetLocals`
(`Simulation/Locals/Declared.lean`) give a generated local for every join and let declaration on
the declaration-producing spine of the current code. Each is a function of a spine membership, so
its restriction to a continuation is one application of a spine constructor. Neither provider has
per-node restriction theorems or an `ofLowering` constructor: `DeclaredLocals` restricts and builds
both providers itself. Each `example` below is the unchanged statement of one retired theorem,
proved by the spine constructor of its node or by the field of `DeclaredLocals.ofLowering`.
-/

namespace CertiLean.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open CertiLean.EmitC.SemanticBridge

namespace DeclaredJoinParameterLocals


/--
The statement of the retired `DeclaredJoinParameterLocals.ofLowering`,
proved by the `joinParameters` field of
`DeclaredLocals.ofLowering`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {code : Code .impure}
    {surfaceBody : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightBody : CertiLean.CompCert.V318.Clight.Statement}
    (lowering :
      EmittedCodeLowering directContext clightContext code surfaceBody
        initialState finalState clightBody) :
    DeclaredJoinParameterLocals directContext clightContext
      lowering.basicInitialState code :=
  (DeclaredLocals.ofLowering lowering).joinParameters

/--
The statement of the retired `DeclaredJoinParameterLocals.joinPointNext`,
proved by the spine constructor
`DeclaredJoinOnSpine.joinNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : FunDecl .impure}
    {next : Code .impure}
    (locals :
      DeclaredJoinParameterLocals directContext clightContext
        loweringState (.jp declaration next)) :
    DeclaredJoinParameterLocals directContext clightContext
      loweringState next := by
  intro target spine
  exact locals (.joinNext declaration next spine)

/--
The statement of the retired `DeclaredJoinParameterLocals.letNext`,
proved by the spine constructor
`DeclaredJoinOnSpine.letNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (locals :
      DeclaredJoinParameterLocals directContext clightContext
        loweringState (.let declaration next))
    (notTail :
      ¬Direct.isTailCall directContext (.let declaration next)) :
    DeclaredJoinParameterLocals directContext clightContext
      loweringState next := by
  intro target spine
  exact locals (.letNext declaration next notTail spine)

/--
The statement of the retired `DeclaredJoinParameterLocals.usizeSetNext`,
proved by the spine constructor
`DeclaredJoinOnSpine.usizeSetNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {objectId : FVarId}
    {index : Nat}
    {valueId : FVarId}
    {next : Code .impure}
    (locals :
      DeclaredJoinParameterLocals directContext clightContext
        loweringState (.uset objectId index valueId next)) :
    DeclaredJoinParameterLocals directContext clightContext
      loweringState next := by
  intro target spine
  exact locals (.usizeSetNext objectId index valueId next spine)

/--
The statement of the retired `DeclaredJoinParameterLocals.scalarSetNext`,
proved by the spine constructor
`DeclaredJoinOnSpine.scalarSetNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {objectId : FVarId}
    {wordIndex offset : Nat}
    {valueId : FVarId}
    {type : Expr}
    {next : Code .impure}
    (locals :
      DeclaredJoinParameterLocals directContext clightContext
        loweringState
        (.sset objectId wordIndex offset valueId type next)) :
    DeclaredJoinParameterLocals directContext clightContext
      loweringState next := by
  intro target spine
  exact
    locals
      (.scalarSetNext objectId wordIndex offset valueId type next spine)

/--
The statement of the retired `DeclaredJoinParameterLocals.incrementNext`,
proved by the spine constructor
`DeclaredJoinOnSpine.incrementNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {objectId : FVarId}
    {count : Nat}
    {check persistent : Bool}
    {next : Code .impure}
    (locals :
      DeclaredJoinParameterLocals directContext clightContext
        loweringState (.inc objectId count check persistent next)) :
    DeclaredJoinParameterLocals directContext clightContext
      loweringState next := by
  intro target spine
  exact locals (.incrementNext objectId count check persistent next spine)

/--
The statement of the retired `DeclaredJoinParameterLocals.decrementNext`,
proved by the spine constructor
`DeclaredJoinOnSpine.decrementNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {objectId : FVarId}
    {count : Nat}
    {check persistent : Bool}
    {objects : Option Nat}
    {next : Code .impure}
    (locals :
      DeclaredJoinParameterLocals directContext clightContext
        loweringState
        (.dec objectId count check persistent objects next)) :
    DeclaredJoinParameterLocals directContext clightContext
      loweringState next := by
  intro target spine
  exact
    locals
      (.decrementNext objectId count check persistent objects next spine)

end DeclaredJoinParameterLocals

namespace DeclaredLetLocals

/--
The statement of the retired `DeclaredLetLocals.ofLowering`,
proved by the `lets` field of `DeclaredLocals.ofLowering`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {code : Code .impure}
    {surfaceBody : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightBody : CertiLean.CompCert.V318.Clight.Statement}
    (lowering :
      EmittedCodeLowering directContext clightContext code surfaceBody
        initialState finalState clightBody) :
    DeclaredLetLocals directContext clightContext
      lowering.basicInitialState code :=
  (DeclaredLocals.ofLowering lowering).lets

/--
The statement of the retired `DeclaredLetLocals.letNext`,
proved by the spine constructor `DeclaredLetOnSpine.letNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (locals :
      DeclaredLetLocals directContext clightContext
        loweringState (.let declaration next))
    (notTail :
      ¬Direct.isTailCall directContext (.let declaration next)) :
    DeclaredLetLocals directContext clightContext
      loweringState next := by
  intro target spine
  exact locals (.letNext declaration next notTail spine)

/--
The statement of the retired `DeclaredLetLocals.joinPointNext`,
proved by the spine constructor `DeclaredLetOnSpine.joinNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : FunDecl .impure}
    {next : Code .impure}
    (locals :
      DeclaredLetLocals directContext clightContext
        loweringState (.jp declaration next)) :
    DeclaredLetLocals directContext clightContext
      loweringState next := by
  intro target spine
  exact locals (.joinNext declaration next spine)

/--
The statement of the retired `DeclaredLetLocals.usizeSetNext`,
proved by the spine constructor `DeclaredLetOnSpine.usizeSetNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {objectId : FVarId}
    {index : Nat}
    {valueId : FVarId}
    {next : Code .impure}
    (locals :
      DeclaredLetLocals directContext clightContext loweringState
        (.uset objectId index valueId next)) :
    DeclaredLetLocals directContext clightContext loweringState
      next := by
  intro target spine
  exact locals (.usizeSetNext objectId index valueId next spine)

/--
The statement of the retired `DeclaredLetLocals.scalarSetNext`,
proved by the spine constructor `DeclaredLetOnSpine.scalarSetNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {objectId : FVarId}
    {wordIndex offset : Nat}
    {valueId : FVarId}
    {type : Expr}
    {next : Code .impure}
    (locals :
      DeclaredLetLocals directContext clightContext loweringState
        (.sset objectId wordIndex offset valueId type next)) :
    DeclaredLetLocals directContext clightContext loweringState
      next := by
  intro target spine
  exact
    locals (.scalarSetNext objectId wordIndex offset valueId type next spine)

/--
The statement of the retired `DeclaredLetLocals.incrementNext`,
proved by the spine constructor `DeclaredLetOnSpine.incrementNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {objectId : FVarId}
    {count : Nat}
    {check persistent : Bool}
    {next : Code .impure}
    (locals :
      DeclaredLetLocals directContext clightContext loweringState
        (.inc objectId count check persistent next)) :
    DeclaredLetLocals directContext clightContext loweringState
      next := by
  intro target spine
  exact locals (.incrementNext objectId count check persistent next spine)

/--
The statement of the retired `DeclaredLetLocals.decrementNext`,
proved by the spine constructor `DeclaredLetOnSpine.decrementNext`.
-/
example
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {objectId : FVarId}
    {count : Nat}
    {check persistent : Bool}
    {objects : Option Nat}
    {next : Code .impure}
    (locals :
      DeclaredLetLocals directContext clightContext loweringState
        (.dec objectId count check persistent objects next)) :
    DeclaredLetLocals directContext clightContext loweringState
      next := by
  intro target spine
  exact
    locals
      (.decrementNext objectId count check persistent objects next spine)

end DeclaredLetLocals

end CertiLean.EmitC.Simulation

end

section

/-!
# Entry of the one-parameter inline helpers from `Entry.unary_nonempty`

The per-helper entry theorems `Entry.unbox_nonempty`, `Entry.pointerTag_nonempty`,
`Entry.toCtor_nonempty`, `Entry.objectPointerData_nonempty`, `Entry.unboxUInt32_nonempty`,
`Entry.resultIsOk_nonempty` and `Entry.resultGetValue_nonempty` are retired. Each `example` below
is the statement of one of them, copied with its binders (the identifiers `ids` are an implicit
argument) and its conclusion, proved by the general theorem `Entry.unary_nonempty` at the helper,
with `rfl` for its parameter and variable lists and the by-value proof of its object-pointer
parameter type: the term that the callers of the helper use.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Entry

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

/-- The statement of the retired `Entry.unbox_nonempty`: entry exists for the exact
`lean_unbox` helper. -/
example {ids : InlineHeaderClight.Identifiers}
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (value : Value)
    (initialMemory : Memory.State) :
    ∃ locals temps bodyMemory,
      Clight1FunctionEntry program runtime
        (Clight1Header.unboxFunction ids) [value]
        initialMemory locals temps bodyMemory :=
  unary_nonempty program runtime _ _ _ value initialMemory rfl rfl (.pointer _ _)

/-- The statement of the retired `Entry.pointerTag_nonempty`: entry exists for the exact
`lean_ptr_tag` helper. -/
example {ids : InlineHeaderClight.Identifiers}
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (value : Value)
    (initialMemory : Memory.State) :
    ∃ locals temps bodyMemory,
      Clight1FunctionEntry program runtime
        (Clight1Header.pointerTagFunction ids) [value]
        initialMemory locals temps bodyMemory :=
  unary_nonempty program runtime _ _ _ value initialMemory rfl rfl (.pointer _ _)

/-- The statement of the retired `Entry.toCtor_nonempty`: entry exists for the exact
`lean_to_ctor` helper. -/
example {ids : InlineHeaderClight.Identifiers}
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (value : Value)
    (initialMemory : Memory.State) :
    ∃ locals temps bodyMemory,
      Clight1FunctionEntry program runtime
        (Clight1Header.toCtorFunction ids) [value]
        initialMemory locals temps bodyMemory :=
  unary_nonempty program runtime _ _ _ value initialMemory rfl rfl (.pointer _ _)

/-- The statement of the retired `Entry.objectPointerData_nonempty`: entry exists for the exact
`lean_ctor_obj_cptr` helper. -/
example {ids : InlineHeaderClight.Identifiers}
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (value : Value)
    (initialMemory : Memory.State) :
    ∃ locals temps bodyMemory,
      Clight1FunctionEntry program runtime
        (Clight1Header.objectPointerDataFunction ids) [value]
        initialMemory locals temps bodyMemory :=
  unary_nonempty program runtime _ _ _ value initialMemory rfl rfl (.pointer _ _)

/-- The statement of the retired `Entry.unboxUInt32_nonempty`: entry exists for the exact
LP64 `lean_unbox_uint32` helper. -/
example {ids : InlineHeaderClight.Identifiers}
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (value : Value)
    (initialMemory : Memory.State) :
    ∃ locals temps bodyMemory,
      Clight1FunctionEntry program runtime
        (Clight1Header.unboxUInt32Function ids) [value]
        initialMemory locals temps bodyMemory :=
  unary_nonempty program runtime _ _ _ value initialMemory rfl rfl (.pointer _ _)

/-- The statement of the retired `Entry.resultIsOk_nonempty`: entry exists for the exact
`lean_io_result_is_ok` helper. -/
example {ids : InlineHeaderClight.Identifiers}
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (value : Value)
    (initialMemory : Memory.State) :
    ∃ locals temps bodyMemory,
      Clight1FunctionEntry program runtime
        (Clight1Header.resultIsOkFunction ids) [value]
        initialMemory locals temps bodyMemory :=
  unary_nonempty program runtime _ _ _ value initialMemory rfl rfl (.pointer _ _)

/-- The statement of the retired `Entry.resultGetValue_nonempty`: entry exists for the exact
`lean_io_result_get_value` helper. -/
example {ids : InlineHeaderClight.Identifiers}
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (value : Value)
    (initialMemory : Memory.State) :
    ∃ locals temps bodyMemory,
      Clight1FunctionEntry program runtime
        (Clight1Header.resultGetValueFunction ids) [value]
        initialMemory locals temps bodyMemory :=
  unary_nonempty program runtime _ _ _ value initialMemory rfl rfl (.pointer _ _)

end CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Entry

end

section

/-!
# Exact body certificates at a located root through `body_of_located`

Each of the retired wrappers `LocatedRoot.body_of_framedLocatedRecursive`,
`body_of_framedLocatedRecursiveOn`, `body_of_countedFramedLocatedRecursive` and
`body_of_countedLocatedRecursiveWith` is one application of `LocatedRoot.body_of_located`
(Data/Root.lean) to its simulation. Each `example` below is the statement of one of them, proved
by that one application: the simulation of the plain, invariant, counted framed or counted (any
result relation) form receives the located entry after `localsUnreserved`. The retired
`LocatedRoot.body_of_locatedRecursive` and `body_of_scalarLocatedRecursive` are restated in the
same way: the last two examples apply the `LocatedRecursive` simulation, and the
`ScalarLocatedRecursive` one after the scalar heap relation, at the located entry.
-/

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Clight1.ScalarBoxing
open CertiLean.EmitC.Clight1.ScalarBoxingExecution
open CertiLean.EmitC.OwnershipIncrement
open CertiLean.EmitC.OwnershipIncrementExecution
open CertiLean.EmitC.OwnershipIncrementFunctionNames
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

namespace CertiLeanTest.Body.LocatedRoot

/-- The exact statement of the retired `LocatedRoot.body_of_framedLocatedRecursive`,
as one application of `LocatedRoot.body_of_located`. -/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory outerMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered continuation}
    (root :
      LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState code emitted)
    (joinPoints : Direct.emitJoinPoints directContext code = .ok [])
    (recursive :
      FramedLocatedRecursive program runtime primitives projectionIds directContext
        lowered continuation continuation entryLocals rootAllocation reserved rootMemory returnType
        sourceJoins sourceResult code)
    (reservedValid : ∀ block, reserved block → rootMemory.validBlock block)
    (rootAvoids : rootAllocation.embedding.Avoids reserved)
    (rootBelow : rootMemory.nextBlock.toNat ≤ rootAllocation.targetNext.toNat)
    (localsUnreserved :
      ∀ {identifier block type}, entryLocals identifier = some (block, type) →
        ¬ reserved block)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (rootFrame : rootMemory.PreservesReservedBlocks reserved outerMemory)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState code
        sourceResult) :
    Nonempty
      (BodyCertificate
        (FramedResultRelation reserved rootMemory returnType
          (ResultRelation program runtime primitives projectionIds
            continuation.callContinuation entryLocals rootAllocation))
        directContext LP64ClightContext.context
        (Clight1FunctionEntry program runtime) lowered continuation
        entryLocals entryTemps outerMemory sourceJoins sourceState code
        sourceResult emitted) :=
  root.body_of_located joinPoints fun located => recursive reservedValid rootAvoids rootBelow
    localsUnreserved located sourceTyped rootExtension rootFrame sourceExecution

/-- The exact statement of the retired `LocatedRoot.body_of_framedLocatedRecursiveOn`,
as one application of `LocatedRoot.body_of_located`. -/
example
    {invariant : Runtime.State → Prop}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory outerMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered continuation}
    (root :
      LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState code emitted)
    (joinPoints : Direct.emitJoinPoints directContext code = .ok [])
    (recursive :
      FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
        lowered continuation continuation entryLocals rootAllocation reserved rootMemory returnType
        sourceJoins sourceResult code)
    (reservedValid : ∀ block, reserved block → rootMemory.validBlock block)
    (rootAvoids : rootAllocation.embedding.Avoids reserved)
    (rootBelow : rootMemory.nextBlock.toNat ≤ rootAllocation.targetNext.toNat)
    (localsUnreserved :
      ∀ {identifier block type}, entryLocals identifier = some (block, type) →
        ¬ reserved block)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (sourceInvariant : invariant sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (rootFrame : rootMemory.PreservesReservedBlocks reserved outerMemory)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState code
        sourceResult) :
    Nonempty
      (BodyCertificate
        (FramedResultRelation reserved rootMemory returnType
          (ResultRelation program runtime primitives projectionIds
            continuation.callContinuation entryLocals rootAllocation))
        directContext LP64ClightContext.context
        (Clight1FunctionEntry program runtime) lowered continuation
        entryLocals entryTemps outerMemory sourceJoins sourceState code
        sourceResult emitted) :=
  root.body_of_located joinPoints fun located => recursive reservedValid rootAvoids rootBelow
    localsUnreserved located sourceTyped sourceInvariant rootExtension rootFrame sourceExecution

/-- The exact statement of the retired `LocatedRoot.body_of_countedFramedLocatedRecursive`,
as one application of `LocatedRoot.body_of_located`. -/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory outerMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {headroom : Nat}
    {fact : Runtime.State → Prop}
    {emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered continuation}
    (root :
      LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState code emitted)
    (joinPoints : Direct.emitJoinPoints directContext code = .ok [])
    (recursive :
      CountedFramedLocatedRecursive program runtime primitives projectionIds directContext
        lowered continuation continuation entryLocals rootAllocation reserved rootMemory returnType
        sourceJoins sourceResult headroom fact code)
    (reservedValid : ∀ block, reserved block → rootMemory.validBlock block)
    (rootAvoids : rootAllocation.embedding.Avoids reserved)
    (rootBelow : rootMemory.nextBlock.toNat ≤ rootAllocation.targetNext.toNat)
    (localsUnreserved :
      ∀ {identifier block type}, entryLocals identifier = some (block, type) →
        ¬ reserved block)
    (counts : CountsReady headroom allocation sourceState outerMemory)
    (holds : fact sourceState)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (rootFrame : rootMemory.PreservesReservedBlocks reserved outerMemory)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState code
        sourceResult) :
    Nonempty
      (BodyCertificate
        (FramedResultRelation reserved rootMemory returnType
          (ResultRelation program runtime primitives projectionIds
            continuation.callContinuation entryLocals rootAllocation))
        directContext LP64ClightContext.context
        (Clight1FunctionEntry program runtime) lowered continuation
        entryLocals entryTemps outerMemory sourceJoins sourceState code
        sourceResult emitted) :=
  root.body_of_located joinPoints fun located => recursive reservedValid rootAvoids rootBelow
    localsUnreserved located counts holds sourceTyped rootExtension rootFrame sourceExecution

/-- The exact statement of the retired `LocatedRoot.body_of_countedLocatedRecursiveWith`,
as one application of `LocatedRoot.body_of_located`. -/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory outerMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    {fact : Runtime.State → Prop}
    {emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered continuation}
    (root :
      LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState code emitted)
    (joinPoints : Direct.emitJoinPoints directContext code = .ok [])
    (recursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered continuation continuation entryLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom fact code)
    (reservedValid : ∀ block, reserved block → rootMemory.validBlock block)
    (rootAvoids : rootAllocation.embedding.Avoids reserved)
    (rootBelow : rootMemory.nextBlock.toNat ≤ rootAllocation.targetNext.toNat)
    (localsUnreserved :
      ∀ {identifier block type}, entryLocals identifier = some (block, type) →
        ¬ reserved block)
    (counts : CountsReady headroom allocation sourceState outerMemory)
    (holds : fact sourceState)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (rootFrame : rootMemory.PreservesReservedBlocks reserved outerMemory)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState code
        sourceResult) :
    Nonempty
      (BodyCertificate resultRelation directContext LP64ClightContext.context
        (Clight1FunctionEntry program runtime) lowered continuation
        entryLocals entryTemps outerMemory sourceJoins sourceState code
        sourceResult emitted) :=
  root.body_of_located joinPoints fun located => recursive reservedValid rootAvoids rootBelow
    localsUnreserved located counts holds sourceTyped rootExtension rootFrame sourceExecution

/-- The exact statement of the retired `LocatedRoot.body_of_locatedRecursive`,
as one application of `LocatedRoot.body_of_located`. -/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {outerMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered continuation}
    {lexicalRoot : Option LexicalRoot}
    (root :
      LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState code emitted lexicalRoot)
    (joinPoints : Direct.emitJoinPoints directContext code = .ok [])
    (recursive :
      LocatedRecursive program runtime primitives projectionIds directContext
        lowered continuation continuation entryLocals rootAllocation sourceJoins
        sourceResult code [] lexicalRoot)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState code
        sourceResult) :
    Nonempty
      (BodyCertificate
        (ResultRelation program runtime primitives projectionIds
          continuation.callContinuation entryLocals rootAllocation)
        directContext LP64ClightContext.context
        (Clight1FunctionEntry program runtime) lowered continuation
        entryLocals entryTemps outerMemory sourceJoins sourceState code
        sourceResult emitted) :=
  root.body_of_located joinPoints fun located =>
    recursive located sourceTyped rootExtension sourceExecution

/-- The exact statement of the retired `LocatedRoot.body_of_scalarLocatedRecursive`,
as one application of `LocatedRoot.body_of_located`. -/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation allocation : BlockAllocation}
    {outerMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered continuation}
    (root :
      LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState code emitted)
    (joinPoints : Direct.emitJoinPoints directContext code = .ok [])
    (recursive :
      ScalarLocatedRecursive program runtime primitives projectionIds
        directContext lowered continuation continuation entryLocals rootAllocation
        sourceJoins sourceResult code)
    (scalars :
      EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
        outerMemory)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends allocation)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState code
        sourceResult) :
    Nonempty
      (BodyCertificate
        (ScalarResultRelation program runtime primitives projectionIds
          continuation.callContinuation entryLocals rootAllocation)
        directContext LP64ClightContext.context
        (Clight1FunctionEntry program runtime) lowered continuation
        entryLocals entryTemps outerMemory sourceJoins sourceState code
        sourceResult emitted) :=
  root.body_of_located joinPoints fun located =>
    recursive located scalars sourceTyped rootExtension sourceExecution

end CertiLeanTest.Body.LocatedRoot

end

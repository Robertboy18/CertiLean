/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Body.Let
import LeanCodegen.Simulation.Concrete.Cases.If
import LeanCodegen.Simulation.Concrete.Data.ProjLet
import LeanCodegen.Simulation.Concrete.Data.Unbox
import LeanCodegen.Simulation.Concrete.Heap.ScalarSet

/-!
# The retired framed and unframed located recursion steps of straight-line code

Each step of `return`, `unreachable`, the optimized byte `if`, the boxed scalar, natural and
scalar literal `let`s, the object projection `let` and the `UInt32` unbox `let` is proved once,
as `LocatedRecursiveWith.<step>` (`Simulation.Concrete.Recursive`), at every root frame, invariant
and result relation. This replaces the unframed `LocatedRecursive` step, its framed twin at
`FramedLocatedRecursive` and the `FramedLocatedRecursiveOn` form. Each `example` below is the
statement of one retired theorem, copied with its binders and conclusion, proved by the generic
step at the frame and invariant of its predicate: `(frame := none) (invariant := none)` with
`trivial` frame facts for `LocatedRecursive`, the root frame `⟨reserved, rootMemory, returnType⟩`
for `FramedLocatedRecursive`, and the invariant as well for `FramedLocatedRecursiveOn`. The
retired framed literal edges and framed scalar setter steps follow. The retired call `let` and
self tail call steps and the framed bodies of `toneOf` and `flipLoop` are in
`LeanCodegenTest.Body.FrameCallSteps`.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

namespace LocatedEntryRelation

/--
The statement of the retired `LocatedEntryRelation.returnRecursive`,
proved by `LocatedRecursiveWith.returnLocal`.
A `return` has a recursive simulation under every execution continuation,
followed by every Clight tail, with lexical entries anchored at every root.
-/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (fvarId : FVarId) :
    LocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult (.return fvarId) clightTail root :=
  LocatedRecursiveWith.returnLocal (frame := none) (invariant := none) (fvarId := fvarId) trivial

/--
The statement of the retired `LocatedEntryRelation.framedReturnRecursive`,
proved by `LocatedRecursiveWith.returnLocal`.
A `return` of a local with the representation of `returnType` (`ReturnReady`) has a framed
recursive simulation under every execution continuation: it frees only the blocks of the callee's
locals, and the returned value, of the local's type in the typed source state, has the generated
type `returnType`. This is `FramedLocatedRecursiveOn.returnLocal` at the empty tail, no root and
the trivial invariant.
-/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (fvarId : FVarId)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType fvarId) :
    FramedLocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory returnType sourceJoins sourceResult (.return fvarId) :=
  LocatedRecursiveWith.returnLocal (fvarId := fvarId) ready

/--
The statement of the retired `FramedLocatedRecursiveOn.returnLocal`,
proved by `LocatedRecursiveWith.returnLocal`.
**A `return` at a Clight tail and a lexical root.** A `return` of a local with the
representation of `returnType` (`ReturnReady`), followed by the Clight statements `clightTail`,
has a framed recursive simulation at `clightTail` and `root` on the states of every invariant
`invariant`, under every execution continuation: it frees only the blocks of the callee's locals,
and the returned value, of the local's type in the typed source state, has the generated type
`returnType`; the Clight statements of `clightTail` are not reached.
-/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {invariant : Runtime.State → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (fvarId : FVarId)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType fvarId) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory returnType sourceJoins sourceResult (.return fvarId) clightTail root :=
  LocatedRecursiveWith.returnLocal (fvarId := fvarId) ready

/--
The statement of the retired `LocatedEntryRelation.unreachableRecursive`,
proved by `LocatedRecursiveWith.unreachable`.
An `unreachable` has a recursive simulation under every execution
continuation, with lexical entries anchored at every root. The emitted block
reaches the Clight call of the noreturn `lean_internal_panic_unreachable`,
resolved through the external declaration retained by `header`, with the
located entry's state relation at the memory of the call.
-/
example
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      UnreachableHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (type : Lean.Expr) :
    LocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult (.unreach type) [] root :=
  LocatedRecursiveWith.unreachable (frame := none) (invariant := none) environment header type

/--
The statement of the retired `LocatedEntryRelation.framedUnreachableRecursive`,
proved by `LocatedRecursiveWith.unreachable`.
`unreach type` has a framed recursive simulation under every execution continuation. The source
result is `.unreachable state`; the emitted block reaches the Clight call of the noreturn
`lean_internal_panic_unreachable`, resolved through the external declaration retained by
`header`, and the world-indexed result relation relates `.unreachable state` to that calling
state. A calling state is not a return state and `.unreachable state` is not a returned value, so
the frame and return-type conditions of `FramedResultRelation` hold.
-/
example
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      UnreachableHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (type : Expr) :
    FramedLocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory returnType sourceJoins sourceResult (.unreach type) :=
  LocatedRecursiveWith.unreachable environment header type

/--
The statement of the retired `LocatedEntryRelation.scalarIfRecursive`, proved
by `LocatedRecursiveWith.scalarIf`.
**Optimized `if` on a byte.** A `cases` block on a discriminant of LCNF type
`UInt8` whose alternatives the emitter lowers to a C `if`
(`caseAlternativesUseSwitch alternatives = false`, that is `[ctor, ctor]` or
`[ctor, default]`) has the recursive simulation property `LocatedRecursive`
when every arm emits no nested join point and has it, at the same
continuations (`scalarIfSimulation` at the result relation of `LocatedRecursive`).
-/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {root : Option LexicalRoot}
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (discriminantType :
      directContext.localType discriminant = some ImpureType.uint8)
    (route : caseAlternativesUseSwitch alternatives = false)
    (armsJoins :
      ∀ alt ∈ alternatives,
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ alternatives,
        LocatedRecursive program runtime primitives projectionIds
          directContext lowered functionContinuation executionContinuation
          targetLocals rootAllocation sourceJoins sourceResult alt.getCode [] root) :
    LocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) [] root :=
  LocatedRecursiveWith.scalarIf (frame := none) (invariant := none)
    compatibility discriminantType route armsJoins
    armsRecursive

/--
The statement of the retired `LocatedEntryRelation.framedScalarIfRecursive`,
proved by `LocatedRecursiveWith.scalarIf`.
**Optimized `if` on a byte.** A `cases` block on a discriminant of LCNF type
`UInt8` whose alternatives the emitter lowers to a C `if`
(`caseAlternativesUseSwitch alternatives = false`, that is `[ctor, ctor]` or
`[ctor, default]`) has the framed recursive simulation property `FramedLocatedRecursive`
when every arm emits no nested join point and has it, at the same
continuations and `reserved` blocks (`scalarIfSimulation` at the framed result relation).
-/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (discriminantType :
      directContext.localType discriminant = some ImpureType.uint8)
    (route : caseAlternativesUseSwitch alternatives = false)
    (armsJoins :
      ∀ alt ∈ alternatives,
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ alternatives,
        FramedLocatedRecursive program runtime primitives projectionIds
          directContext lowered functionContinuation executionContinuation
          targetLocals rootAllocation reserved rootMemory returnType sourceJoins sourceResult
            alt.getCode) :
    FramedLocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType sourceJoins sourceResult
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) :=
  LocatedRecursiveWith.scalarIf compatibility discriminantType route armsJoins armsRecursive

/--
The statement of the retired `LocatedEntryRelation.scalarTwoConstructorRecursive`,
proved by `LocatedRecursiveWith.scalarTwoConstructor`.
**Optimized two-constructor `if` on a byte.** A `cases` block on a
discriminant of LCNF type `UInt8` with alternatives
`[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]` has the
recursive simulation property `LocatedRecursive` when both arms emit no
nested join point and have it, at the same continuations: `LocatedRecursiveWith.scalarIf` at
these alternatives.
-/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {firstInfo secondInfo : CtorInfo}
    {firstBody secondBody : Code .impure}
    {root : Option LexicalRoot}
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (discriminantType :
      directContext.localType discriminant = some ImpureType.uint8)
    (armsJoins :
      ∀ alt ∈ [Alt.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody],
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ [Alt.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody],
        LocatedRecursive program runtime primitives projectionIds
          directContext lowered functionContinuation executionContinuation
          targetLocals rootAllocation sourceJoins sourceResult alt.getCode [] root) :
    LocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult
      (.cases
        (.mk typeName resultType discriminant
          ⟨[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]⟩))
      [] root :=
  LocatedRecursiveWith.scalarTwoConstructor (frame := none) (invariant := none)
    compatibility discriminantType
    armsJoins armsRecursive

/--
The statement of the retired `LocatedEntryRelation.framedScalarTwoConstructorRecursive`,
proved by `LocatedRecursiveWith.scalarTwoConstructor`.
**Optimized two-constructor `if` on a byte.** A `cases` block on a
discriminant of LCNF type `UInt8` with alternatives
`[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]` has the
framed recursive simulation property `FramedLocatedRecursive` when both arms emit no
nested join point and have it, at the same continuations and `reserved` blocks; the dispatch
leaves the target memory unchanged: `LocatedRecursiveWith.scalarIf` at these alternatives.
-/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {firstInfo secondInfo : CtorInfo}
    {firstBody secondBody : Code .impure}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (discriminantType :
      directContext.localType discriminant = some ImpureType.uint8)
    (armsJoins :
      ∀ alt ∈ [Alt.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody],
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ [Alt.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody],
        FramedLocatedRecursive program runtime primitives projectionIds
          directContext lowered functionContinuation executionContinuation
          targetLocals rootAllocation reserved rootMemory returnType sourceJoins sourceResult
            alt.getCode) :
    FramedLocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType sourceJoins sourceResult
      (.cases
        (.mk typeName resultType discriminant
          ⟨[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]⟩)) :=
  LocatedRecursiveWith.scalarTwoConstructor compatibility discriminantType armsJoins
    armsRecursive

/--
The statement of the retired `LocatedEntryRelation.boxedScalarLetRecursive`,
proved by `LocatedRecursiveWith.boxedScalarLet`.
A `let` of a value that lowers to `lean_box(index)` for an index below `2 ^ 31`
(`Clight1.BoxedScalarValue index`: `◾` at the index `0`, or a constructor with
no runtime field at its constructor index) with an object-represented
destination extends a recursive simulation of its continuation code to the
`let`, under the same execution continuation. The source step yields the boxed
scalar `index` in the unchanged state; the step is the world-indexed edge
(`boxedScalarLetEdge`), which runs the source-stage `lean_box(index)` exposed
by `boxHeader`.
-/
example
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {index : Nat}
    (valueShape : Clight1.BoxedScalarValue index declaration.value)
    (fit : index < 2 ^ 31)
    (objectType : Direct.isObjectType declaration.type = true)
    (nextRecursive :
      LocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult next) :
    LocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult (.let declaration next) :=
  LocatedRecursiveWith.boxedScalarLet (frame := none) (invariant := none) environment boxHeader
    literalRefinement valueShape fit objectType trivial nextRecursive

/--
The statement of the retired `LocatedEntryRelation.framedBoxedScalarLetRecursive`,
proved by `LocatedRecursiveWith.boxedScalarLet`.
A `let` of a value that lowers to `lean_box(index)` for an index below `2 ^ 31`
(`Clight1.BoxedScalarValue index`: `◾` at the index `0`, or a constructor with no runtime field at
its constructor index) with an object-represented destination extends a framed recursive
simulation of its continuation code on the states of `invariant`, which the `let` preserves
(`preserves`), to the `let`, under the same execution continuation. The source step yields the
boxed scalar `index` in the unchanged state (`Clight1.BoxedScalarValue.evalLet_result`); the step
is the world-indexed edge (`boxedScalarLetEdge`), which runs the source-stage `lean_box(index)`
exposed by `boxHeader`; the call preserves every existing block and the assignment writes the
destination local, whose block is not reserved.
-/
example
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {invariant : Runtime.State → Prop}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {index : Nat}
    (valueShape : Clight1.BoxedScalarValue index declaration.value)
    (fit : index < 2 ^ 31)
    (objectType : Direct.isObjectType declaration.type = true)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory returnType sourceJoins sourceResult next) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory returnType sourceJoins sourceResult (.let declaration next) :=
  LocatedRecursiveWith.boxedScalarLet environment boxHeader literalRefinement
    valueShape fit objectType preserves nextRecursive

/--
The statement of the retired `LocatedEntryRelation.naturalLetRecursive`,
proved by `LocatedRecursiveWith.naturalLet`.
A `let` of a natural literal below `UInt32.size` with an object-represented
destination extends a recursive simulation of its continuation code to the
`let`, under the same execution continuation. The step is the world-indexed
small-natural edge, which runs the source-stage `lean_unsigned_to_nat`
exposed by `literalHeader`; `literalRefinement` states that every literal
step of the primitive set is a step of the concrete literal relation. It is
`naturalLetSimulation` with the simulation of the continuation at the edge's located entry.
-/
example
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : Nat}
    (valueShape : declaration.value = .lit (.nat literal))
    (range : literal < UInt32.size)
    (objectType : Direct.isObjectType declaration.type = true)
    (nextRecursive :
      LocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult next) :
    LocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult (.let declaration next) :=
  LocatedRecursiveWith.naturalLet (frame := none) (invariant := none) environment literalHeader
    literalRefinement valueShape range objectType trivial nextRecursive

/--
The statement of the retired `LocatedEntryRelation.framedNaturalLetRecursive`,
proved by `LocatedRecursiveWith.naturalLet`.
A `let` of a natural literal below `UInt32.size` with an object-represented destination extends a
framed recursive simulation of its continuation code on the states of `invariant`, which the `let`
preserves (`preserves`), to the `let`, under the same execution continuation. The step is the
world-indexed small-natural edge, which runs the source-stage `lean_unsigned_to_nat` exposed by
`literalHeader`; `literalRefinement` states that every literal step of the primitive set is a step
of the concrete literal relation. The call preserves every existing block and the assignment writes
the destination local, whose block is not reserved. It is `naturalLetSimulation` with these frame
facts.
-/
example
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {invariant : Runtime.State → Prop}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : Nat}
    (valueShape : declaration.value = .lit (.nat literal))
    (range : literal < UInt32.size)
    (objectType : Direct.isObjectType declaration.type = true)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory returnType sourceJoins sourceResult next) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory returnType sourceJoins sourceResult (.let declaration next) :=
  LocatedRecursiveWith.naturalLet environment literalHeader literalRefinement
    valueShape range objectType preserves nextRecursive

/--
The statement of the retired `LocatedEntryRelation.scalarLetRecursive`,
proved by `LocatedRecursiveWith.scalarLet`.
A `let` of an unboxed scalar literal extends a recursive simulation of its
continuation code to the `let`, under the same execution continuation and
with lexical entries anchored at the same root. The
step is the world-indexed scalar-literal edge, a direct assignment;
`literalRefinement` states that every literal step of the primitive set is a
step of the concrete literal relation.
-/
example
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {root : Option LexicalRoot}
    (environment :
      ScalarLiteralProgramEnvironment certified
        functionDeclaration directContext)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : LitValue}
    (valueShape : declaration.value = .lit literal)
    (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
    (nextRecursive :
      LocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult next [] root) :
    LocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult (.let declaration next) [] root :=
  LocatedRecursiveWith.scalarLet (frame := none) (invariant := none) environment literalRefinement
    valueShape scalarLiteral trivial nextRecursive

/--
The statement of the retired `LocatedEntryRelation.framedScalarLetRecursive`,
proved by `LocatedRecursiveWith.scalarLet`.
A `let` of an unboxed scalar literal followed by the Clight statements `clightTail` extends a
framed recursive simulation of its continuation code at `clightTail` and the lexical root `root`
on the states of `invariant`, which the `let` preserves (`preserves`), to the `let`, under the
same execution continuation; the tail is empty and the root absent at the callee bodies. The step
assigns the literal to the destination local, whose block is not reserved. `literalRefinement`
states that every literal step of the primitive set is a step of the concrete literal relation.
-/
example
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {invariant : Runtime.State → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (environment :
      ScalarLiteralProgramEnvironment certified
        functionDeclaration directContext)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : LitValue}
    (valueShape : declaration.value = .lit literal)
    (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory returnType sourceJoins sourceResult next clightTail root) :
    FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory returnType sourceJoins sourceResult (.let declaration next) clightTail
      root :=
  LocatedRecursiveWith.scalarLet environment literalRefinement valueShape
    scalarLiteral preserves nextRecursive

/--
The statement of the retired `LocatedEntryRelation.projectionLetRecursive`,
proved by `LocatedRecursiveWith.projectionLet`.
A `let y := x.i` (`oproj`) whose result type is an object type extends a
recursive simulation of its continuation code to the `let`, under the same
execution continuation, at the projection identifiers of the generated-main
inline header. `certificate` gives the generated-main definitions of the
program and `composites_eq` its composite environment; `functionNames` the
function's emitted names, and `compatibility` the LP64 literal target of the
direct context. The step calls `lean_ctor_get` and assigns its result to the
destination local.
-/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (certificate :
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {index : Nat}
    {objectId : FVarId}
    (valueShape : declaration.value = .oproj index objectId)
    (objectType : Direct.isObjectType declaration.type = true)
    (nextRecursive :
      LocatedRecursive program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext
        lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult next) :
    LocatedRecursive program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext
      lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult (.let declaration next) :=
  LocatedRecursiveWith.projectionLet (frame := none) (invariant := none) certificate composites_eq
    functionNames compatibility valueShape objectType trivial nextRecursive

/--
The statement of the retired `LocatedEntryRelation.framedProjectionLetRecursive`,
proved by `LocatedRecursiveWith.projectionLet`.
A `let y := x.i` (`oproj`) whose result type is an object type extends a framed recursive
simulation of its continuation code on the states of `invariant`, which the `let` preserves
(`preserves`), to the `let`, under the same execution continuation, at the projection
identifiers of the generated-main inline header. `certificate` gives the generated-main
definitions of the program and `composites_eq` its composite environment; `functionNames` the
function's emitted names, and `compatibility` the LP64 literal target of the direct context. The
step calls `lean_ctor_get`, which preserves every existing block, and assigns its result to the
destination local, whose block is not reserved.
-/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {invariant : Runtime.State → Prop}
    (certificate :
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {index : Nat}
    {objectId : FVarId}
    (valueShape : declaration.value = .oproj index objectId)
    (objectType : Direct.isObjectType declaration.type = true)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveOn invariant program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext
        lowered functionContinuation executionContinuation targetLocals
        rootAllocation reserved rootMemory returnType sourceJoins sourceResult next) :
    FramedLocatedRecursiveOn invariant program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext
      lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType sourceJoins sourceResult
      (.let declaration next) :=
  LocatedRecursiveWith.projectionLet certificate composites_eq functionNames
    compatibility valueShape objectType preserves nextRecursive

/--
The statement of the retired `LocatedEntryRelation.unboxUInt32LetRecursive`,
proved by `LocatedRecursiveWith.unboxUInt32Let`.
A `let y : UInt32 := unbox x` extends a recursive simulation of its
continuation code to the `let`, under the same execution continuation, at the
projection identifiers of the generated-main inline header. `certificate`
gives the generated-main definitions of the program, `functionNames` the
function's emitted names, and `boxing` that the unbox field of `primitives`
refines the concrete `UnboxEvaluation`. The step calls `lean_unbox_uint32`
and assigns its result to the destination local.
-/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (certificate :
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxing : LeanCodegen.Runtime.BoxingRefinement primitives)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {valueId : FVarId}
    (valueShape : declaration.value = .unbox valueId)
    (declarationType : declaration.type = ImpureType.uint32)
    (nextRecursive :
      LocatedRecursive program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext
        lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult next) :
    LocatedRecursive program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext
      lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult (.let declaration next) :=
  LocatedRecursiveWith.unboxUInt32Let (frame := none) (invariant := none)
    certificate functionNames boxing
    valueShape declarationType trivial nextRecursive

/--
The statement of the retired `LocatedEntryRelation.framedUnboxUInt32LetRecursive`,
proved by `LocatedRecursiveWith.unboxUInt32Let`.
A `let y : UInt32 := unbox x` extends a framed recursive simulation of its continuation code on the
states of `invariant`, which the `let` preserves (`preserves`), to the `let`, under the same
execution continuation, at the projection identifiers of the generated-main inline header.
`certificate` gives the generated-main definitions of the program, `functionNames` the function's
emitted names, and `boxing` that the unbox field of `primitives` refines the concrete
`UnboxEvaluation`. The step calls `lean_unbox_uint32`, which preserves every existing block, and
assigns its result to the destination local, whose block is not reserved.
-/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {invariant : Runtime.State → Prop}
    (certificate :
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxing : LeanCodegen.Runtime.BoxingRefinement primitives)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {valueId : FVarId}
    (valueShape : declaration.value = .unbox valueId)
    (declarationType : declaration.type = ImpureType.uint32)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      FramedLocatedRecursiveOn invariant program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext
        lowered functionContinuation executionContinuation targetLocals
        rootAllocation reserved rootMemory returnType sourceJoins sourceResult next) :
    FramedLocatedRecursiveOn invariant program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext
      lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType sourceJoins sourceResult
      (.let declaration next) :=
  LocatedRecursiveWith.unboxUInt32Let certificate functionNames boxing valueShape declarationType
    preserves nextRecursive

end LocatedEntryRelation

/-! ## The retired framed literal edges

Each `example` is the statement of the retired
`NaturalLetProgramEnvironment.framedNaturalLetEdge` or
`ScalarLiteralProgramEnvironment.framedScalarLiteralEdge`, proved by the unframed edge at the
located relation of a framed relation, composed with `FramedNaturalLetEdge.ofEdge` or
`FramedScalarLiteralEdge.ofEdge`.
-/

/--
The statement of the retired `NaturalLetProgramEnvironment.framedNaturalLetEdge`,
proved by `ErasedLetProgramEnvironment.naturalLetEdge` and `FramedNaturalLetEdge.ofEdge`.
Construct a complete small-natural edge while retaining the complete-program local-frame
baseline at its recursive child.
-/
example
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {function : Clight.Function}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext function)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {functionStringTable : ToClight.StringTable}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : Runtime.State}
    {sourceValue : Runtime.Value}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {value : Nat}
    {clightTail : List Clight.Statement}
    (located :
      FramedLocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation initialMemory sourceJoins
        sourceState (.let declaration next) clightTail)
    (range : value < UInt32.size)
    (valueShape : declaration.value = .lit (.nat value))
    (valueStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        declaration.value evaluatedState sourceValue)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (objectType : Direct.isObjectType declaration.type = true)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false) :
    Nonempty
      (FramedNaturalLetEdge program runtime primitives header
        projectionIds directContext function functionStringTable
        functionContinuation executionContinuation loweringState targetLocals
        targetTemps allocation initialMemory sourceJoins sourceState declaration
        next value clightTail) := by
  rcases
      environment.naturalLetEdge header projectionIds located.located range
        valueShape valueStep literalRefinement objectType notTail with
    ⟨edge⟩
  exact ⟨FramedNaturalLetEdge.ofEdge located notTail edge⟩

/--
The statement of the retired `ScalarLiteralProgramEnvironment.framedScalarLiteralEdge`,
proved by `ScalarLiteralProgramEnvironment.scalarLiteralEdge` and
`FramedScalarLiteralEdge.ofEdge`. Construct a complete scalar-literal edge while retaining the
initialized complete-program memory beneath the generated local frame.
-/
example
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    (environment :
      ScalarLiteralProgramEnvironment certified
        functionDeclaration directContext)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState evaluatedState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {literal : LitValue}
    {sourceValue : Runtime.Value}
    {clightTail : List Clight.Statement}
    (located :
      FramedLocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation initialMemory sourceJoins
        sourceState (.let declaration next) clightTail)
    (scalar : LiteralLowering.IsScalarLiteral literal)
    (valueShape : declaration.value = .lit literal)
    (valueStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        declaration.value evaluatedState sourceValue)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
    Nonempty
      (FramedScalarLiteralEdge program runtime primitives
        projectionIds directContext function functionStringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        initialMemory sourceJoins sourceState declaration next literal
        clightTail) := by
  rcases
      environment.scalarLiteralEdge program runtime primitives projectionIds
        located.located scalar valueShape valueStep notTail
        literalRefinement with
    ⟨edge⟩
  exact ⟨FramedScalarLiteralEdge.ofEdge located notTail edge⟩

/-! ## The retired framed scalar setter steps

The four scalar setter steps of `Data/ScalarSet.lean` and `Data/ScalarSetInternal.lean` are
proved once, at every root frame, over `WritableLocatedRecursiveWith frame readback`; they replace
their framed twins. Each `example` below is the statement of one retired theorem, proved by
the generic step at the root frame `⟨reserved, rootMemory, returnType⟩` and `readback := false`
(`WritableFramedLocatedRecursive`).
-/

namespace LocatedEntryRelation

open LeanCodegen.EmitC.Correspondence

/--
The statement of the retired `LocatedEntryRelation.framedScalarSetRecursive`,
proved by `LocatedEntryRelation.scalarSetRecursive`
(`Data/ScalarSet.lean`).
`sset objectId[wordIndex, offset] : type := valueId; next` extends a writable framed simulation
of `next` for `objectId` to the `sset`, under the same execution continuation and frame, for any
runtime that includes the scalar-setter layer. The step (`exists_scalarSetStep`) is the
generated call of `lean_ctor_set_<type>`, which stores the value at byte
`8 + 8 * wordIndex + offset` of the object's block; the object's address is below
`allocation.sourceNext` and the world's embedding avoids the reserved blocks, so that block is not
reserved.
`environment`, `setterHeader`, `littleEndian`, `offsetFit` and `aligned` are as in
`scalarSetRecursive`.
-/
example
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (includes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (littleEndian : primitives.byteOrder = .little)
    {objectId valueId : FVarId}
    {wordIndex offset : Nat}
    {type : Expr}
    {next : Code .impure}
    (setterHeader :
      ∀ {fieldType : ScalarFieldType}, fieldType.supported.expr = type →
        ScalarSetHeaderClight.HeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader fieldType)
    (offsetFit : 8 * wordIndex + offset < UInt32.size)
    (aligned :
      Int.ofNat (8 + 8 * wordIndex + offset) %
          ScalarSetRuntimeLayer.storeAlignment type =
        0)
    (nextRecursive :
      WritableFramedLocatedRecursive program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType sourceJoins sourceResult objectId next) :
    WritableFramedLocatedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult objectId
      (.sset objectId wordIndex offset valueId type next) :=
  scalarSetRecursive includes environment littleEndian setterHeader offsetFit aligned nextRecursive

/--
The statement of the retired `LocatedEntryRelation.framedUSizeSetRecursive`,
proved by `LocatedEntryRelation.usizeSetRecursive`
(`Data/ScalarSet.lean`).
`uset objectId[index] := valueId; next` extends a writable framed simulation of `next` for
`objectId` to the `uset`, under the same execution continuation and frame, for any runtime that
includes the scalar-setter layer. The step (`exists_usizeSetStep`) is the generated call of
`lean_ctor_set_usize`, which stores the value at byte `8 + 8 * index` of the object's block;
the object's address is below `allocation.sourceNext` and the world's embedding avoids the reserved
blocks, so that block is not reserved. `environment`, `setterHeader` and `indexFit` are as in
`usizeSetRecursive`.
-/
example
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (includes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (setterHeader :
      USizeSetHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    {objectId valueId : FVarId}
    {index : Nat}
    {next : Code .impure}
    (indexFit : index < UInt32.size)
    (nextRecursive :
      WritableFramedLocatedRecursive program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType sourceJoins sourceResult objectId next) :
    WritableFramedLocatedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult objectId (.uset objectId index valueId next) :=
  usizeSetRecursive includes environment setterHeader indexFit nextRecursive

/--
The statement of the retired `LocatedEntryRelation.framedScalarSetInternalRecursive`,
proved by `LocatedEntryRelation.scalarSetInternalRecursive`
(`Data/ScalarSetInternal.lean`).
`sset objectId[wordIndex, offset] : type := valueId; next` extends a writable framed simulation
of `next` for `objectId` to the `sset`, under the same execution continuation and frame, when
the runtime header of the checked program defines the integer setters as Clight1 functions. The
step (`exists_scalarSetInternalStep`) runs the body of `lean_ctor_set_<type>`, which stores the
value at byte `8 + 8 * wordIndex + offset` of the object's block in an extended world: the
reserved blocks are valid in the root memory, whose frontier the entry memory keeps, and the
world's embedding avoids them, so the step keeps them. `environment`, `emittedProgram`,
`composites_eq`, `setters`, `littleEndian`, `integer`, `offsetFit` and `aligned` are as in
`scalarSetInternalRecursive`.
-/
example
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (emittedProgram :
      Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites =
        Program.GeneratedMainInlineHeader.compositeEnvironment)
    (setters :
      DataSetterRuntimeHeaderClight.SetterBoundaryCertificate
        LP64ClightContext.context runtimeHeader
        Program.GeneratedMainInlineHeader.identifiers
        ConstructorSetter.identifiers)
    (littleEndian : primitives.byteOrder = .little)
    {objectId valueId : FVarId}
    {wordIndex offset : Nat}
    {type : Expr}
    {next : Code .impure}
    (integer :
      ∀ {fieldType : ScalarFieldType}, fieldType.supported.expr = type →
        (DataSetterRuntimeHeaderClight.scalarSetIdentifier?
          ConstructorSetter.identifiers fieldType).isSome)
    (offsetFit : 8 * wordIndex + offset < UInt32.size)
    (aligned :
      Int.ofNat (8 + 8 * wordIndex + offset) %
          ScalarSetRuntimeLayer.storeAlignment type =
        0)
    (nextRecursive :
      WritableFramedLocatedRecursive program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType sourceJoins sourceResult objectId next) :
    WritableFramedLocatedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult objectId
      (.sset objectId wordIndex offset valueId type next) :=
  scalarSetInternalRecursive environment emittedProgram composites_eq setters littleEndian integer
    offsetFit aligned nextRecursive

/--
The statement of the retired `LocatedEntryRelation.framedUSizeSetInternalRecursive`,
proved by `LocatedEntryRelation.usizeSetInternalRecursive`
(`Data/ScalarSetInternal.lean`).
`uset objectId[index] := valueId; next` extends a writable framed simulation of `next` for
`objectId` to the `uset`, under the same execution continuation and frame, when the runtime
header of the checked program defines the setters as Clight1 functions. The step
(`exists_usizeSetInternalStep`) runs the body of `lean_ctor_set_usize`, which stores the value
at byte `8 + 8 * index` of the object's block in an extended world; it keeps the reserved
blocks as in `framedScalarSetInternalRecursive`. `environment`, `emittedProgram`,
`composites_eq`, `setters` and `indexFit` are as in `usizeSetInternalRecursive`.
-/
example
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (emittedProgram :
      Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites =
        Program.GeneratedMainInlineHeader.compositeEnvironment)
    (setters :
      DataSetterRuntimeHeaderClight.SetterBoundaryCertificate
        LP64ClightContext.context runtimeHeader
        Program.GeneratedMainInlineHeader.identifiers
        ConstructorSetter.identifiers)
    {objectId valueId : FVarId}
    {index : Nat}
    {next : Code .impure}
    (indexFit : index < UInt32.size)
    (nextRecursive :
      WritableFramedLocatedRecursive program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType sourceJoins sourceResult objectId next) :
    WritableFramedLocatedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult objectId (.uset objectId index valueId next) :=
  usizeSetInternalRecursive environment emittedProgram composites_eq setters indexFit nextRecursive

end LocatedEntryRelation

end LeanCodegen.CompCert.V318.Concrete.Runtime

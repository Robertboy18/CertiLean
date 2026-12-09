/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Call.Callee
import LeanCodegen.Simulation.Concrete.Call.Let
import LeanCodegen.Simulation.Concrete.Data.ScalarSetInternal
import LeanCodegen.Simulation.Concrete.Closure.LetStep

/-!
# The bodies the framed steps cover

`CalleeBodyReadyAt complete program runtime projectionIds P primitives functions callee counted
pointers code` certifies that the framed body steps of `Call/Framed.lean` and `Call/Let.lean`
cover `code`, a body of the generated function `callee` of the module `P` that reads the ground
statics of the table `pointers`. It is built by induction on the body, one constructor for each
construct, with the facts the step of that construct uses:

* `return`: `LocatedRecursiveWith.returnLocal`;
* `unreachable`: `LocatedRecursiveWith.unreachable`, which relates the source result `.unreachable`
  to the Clight call of the noreturn `lean_internal_panic_unreachable` and claims nothing after it;
* `erased`, a `let` of `◾` at an object type: `framedErasedLetRecursive`;
* `scalarConstructor`, a `let` of a constructor with no runtime field and an index below `2 ^ 31`
  at an object type, whose source value is the boxed scalar of its index and whose C code is
  `lean_box(index)`: `LocatedRecursiveWith.boxedScalarLet`;
* `natural`, a `let` of a natural literal below `UInt32.size`: `LocatedRecursiveWith.naturalLet`;
* `scalarLiteral`, a `let` of an unboxed scalar literal: `LocatedRecursiveWith.scalarLet`;
* `box`, a `let` of `box y` for a scalar type the emitter boxes: `boxLetFramedRecursive`;
* `constructor`, a `let` of a constructor with a field: `referenceConstructorLetFramedRecursive`;
* `constructorSetters`, a `let` of a constructor with a field followed by its front chain of
  `sset` and `uset` setters (`ScalarSetChain.strip`):
  `referenceConstructorLetStripFramedRecursive`;
* `projection`, a `let` of an object field (`oproj`): `LocatedRecursiveWith.projectionLet`;
* `unboxUInt32`, a `let` of `unbox y` at type `UInt32`: `LocatedRecursiveWith.unboxUInt32Let`;
* `call`, a `let` of the full application of a declaration of the module (`CallLet`) that is not a
  self tail call (the callee may be the current function): `LocatedRecursiveWith.callLet`;
* `externCall`, a `let` of the full application of a modeled extern (`ExternCallLet`) that is
  not a self tail call: `LocatedRecursiveWith.externCallLet`;
* `persistentInc`, a persistent increment `inc x n c true`: `persistentIncRecursive`;
* `persistentDec`, a persistent decrement `dec x n c true k`, whose source decrement is the
  concrete reference decrement: `persistentDecRecursive`;
* `scalarIf`, a `cases` on a `UInt8` local lowered to a C `if`, every arm certified:
  `LocatedRecursiveWith.scalarIf`;
* `scalarSwitch`, a `cases` on a `uint8_t` local lowered to a C `switch`, every arm certified:
  `framedScalarSwitchRecursive`;
* `groundRead`, a `let` of a ground static of the table `pointers`:
  `LocatedRecursiveWith.groundReadLet`;
* `onceRead`, a `let` of a closed term read through its once cell, an entry of the table `cells`
  of `CalleeBodyReadyWith`: `LocatedRecursiveWith.onceReadLet`.

`CalleeBodyReadyAt` is `CalleeBodyReadyWith` with no once read.

The shape facts of each constructor are decided by the kernel (`rfl`, `decide`). A call let has
variable arguments with the parameter types of the callee, by the Boolean check
`CallParameterTypes.checkModule`, and the result type of the callee, by the Boolean check
`CallResultType.checkModule` (`CallResultType.checkExtern` for an extern), from which the
simulation derives that every closed call returns a value of the `let`'s type
(`CallResultType.of_checkModule`, `CallResultType.of_checkExtern` in `Call/Let.lean`).

`CalleeBodyReady.emitJoinPoints_eq`: a certified body emits no join point outside its `cases`
arms. The simulation of a certified body is in `Body/Callee.lean`.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/--
`CalleeBodyReady complete program runtime projectionIds P primitives functions callee code`
certifies that the framed steps cover the body `code` of the generated function `callee`, a
declaration of the module `P` whose Clight functions `functions` maps, in the checked program
`program` assembled from `certified`, run over `runtime` and the primitive set `primitives`:

* `return x`;
* `unreach`, with the header certificate of `lean_internal_panic_unreachable`;
* `let x := ◾; next` with an object-represented destination, with the header certificate of the
  source-stage `lean_box` and the literal steps of `primitives` steps of the concrete literal
  relation;
* `let x := ctor info arguments; next` of a constructor with no runtime field (`size`, `usize`
  and `ssize` zero) and the index `0`, whose source value is the boxed scalar `0` and whose C code
  is `lean_box(0)`, with an object-represented destination, with the header certificate of the
  source-stage `lean_box` and the literal steps of `primitives` steps of the concrete literal
  relation;
* `let x := n; next` of a natural literal below `UInt32.size` with an object-represented
  destination, with the header certificate of the source-stage `lean_unsigned_to_nat` and the
  literal steps of `primitives` steps of the concrete literal relation;
* `let x := lit; next` of an unboxed scalar literal, with the literal steps of `primitives` steps
  of the concrete literal relation;
* `let x := box y; next`, with a runtime that includes the specialized-boxing layer, the header
  certificate of the helper of each boxed type, the box steps of `primitives` concrete box steps
  and a little-endian byte order;
* `let x := ctor info arguments; next` of a constructor with a field, with a runtime that
  includes the constructor layer and the header certificate of `lean_ctor_set`;
* `let x := ctor info arguments; next` of a constructor with a field when the code after the
  front chain of setters `sset x[w, k] : t := y` and `uset x[i] := y` of `next`
  (`ScalarSetChain.strip x next`) is certified, with a runtime that includes the constructor and
  scalar-setter layers, the header certificate of `lean_ctor_set`, the setter routes of the
  runtime header (`ScalarSetters`) and a little-endian byte order;
* `let x := y.i; next` (`oproj`) with an object-represented destination, at the projection
  identifiers of the generated-main inline header, in a program that defines the transparent
  helpers of that header (`EmittedProgram.Certificate`) and has its composite environment;
* `let x : UInt32 := unbox y; next`, at the projection identifiers of the generated-main inline
  header, in a program that defines the transparent helpers of that header, with the unbox steps
  of `primitives` concrete unbox steps;
* `let x := f arguments; next` of a declaration `f` of the module (`CallLet`) or of an
  modeled extern (`ExternCallLet`), whose arguments are variables with the parameter types
  of every declaration of `P` named `f` (`CallParameterTypes.checkModule`), and whose result
  type has the representation of the `let`'s type: for a declaration, the result type of every
  declaration of `P` named `f` (`CallResultType.checkModule`); for an extern, which no
  declaration of `P` names and whose calls in `primitives` are modeled extern steps
  (`Source.Model.Prim`), the type of its specification (`CallResultType.checkExtern`);
* `inc x n c true; next`, a persistent increment, for every count and check flag;
* `dec x n c true k; next`, a persistent decrement, for every count, check flag and object count,
  when the decrement and deletion steps of `primitives` are the concrete relations
  (`DecrementRefinement`);
* `cases` on a local of type `UInt8` that the emitter lowers to a C `if` (the alternatives
  `[ctor, ctor]` or `[ctor, default]`), with every arm certified;
* `cases` on a local of `uint8_t` type that the emitter lowers to a C `switch`, with every arm
  certified;
* `inc x n c false; next`, a nonpersistent increment by `n ≤ LEAN_RC_INC_MAX = 0x10000`, only when
  `counted = true`, with a runtime that includes the reference-count layer and the header
  certificate of the four increment declarations; its step is a counted one at headroom `0`, where
  a count without room saturates to `RefCount.stuck`;
* `pap`, a `let` of the partial application `pap f ys` of variables and erased arguments at an
  object type, only when `counted = true`, with a runtime that includes the closure layer, the
  header certificate of `lean_alloc_closure` and `lean_closure_set` (neither of which is a local of
  the function), the header certificate of `lean_box` when some argument is erased (EmitC passes
  `lean_box(0)` for it), the
  emitted C function of `f` with an arity below `2 ^ 16` and the code pointer `code f` of its
  block (`PapLetCallee`), and partial applications of `f` that allocate the closure at the arity
  of `f` (`partialApply`); its step is the counted `countedPapLetRecursive`, which writes the
  fresh closure's count `1`;
* `groundRead`, a `let` of a closed constant `g` (`fap g #[]` at an object type) of the module
  that is not the current function, an ordinary declaration with no parameter whose reference mode
  is not `closedTerm` (`simpleGround`, read through its pointer global, or `ordinary`, read from
  its `lean_object *` global) and whose C name resolves to an identifier that is not a local of the
  function,
  only when `(g, identifier)` is an entry of the table `pointers`; its step is
  `LocatedRecursiveWith.groundReadLet`, which reads the pointer that the static of `identifier`
  holds;
* `onceRead`, a `let` of a closed term `c` (`fap c #[]`) at an IR type whose closed-term read is
  the once function `once` (`EmitC.Direct.closedTermReadName`: `lean_obj_once` at the object
  types, `lean_uint8_once` to `lean_usize_once`, `lean_float32_once` and `lean_float_once` at the
  scalar types) that is not the current function, an ordinary declaration with no parameter whose
  reference mode is `closedTerm`, only when `(c, type, slot, cell)` is an entry of the table
  `cells`, with the identifiers of `c`, `c_once`, `_init_c` and `once` (none of them a local of the
  function), a program that defines `once` as its Clight1 body at the slot type and defines
  `_init_c`, and the cell layout with `state` at offset zero; its step is
  `LocatedRecursiveWith.onceReadLet`, the warm path of the once read;

where every `next` is certified at the same `counted`, `pointers` and `cells`.
`CalleeBodyReadyAt` is `CalleeBodyReadyWith` with no once read (`cells = []`), and
`CalleeBodyReady` is `CalleeBodyReadyAt` at `counted = false` and `pointers = []`.
-/
inductive CalleeBodyReadyWith
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (primitives : Runtime.Primitives)
    (functions : Name → Option Clight.Function)
    (callee : GeneratedCallee program runtime)
    (counted : Bool)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    Code .impure → Prop where
  | return (fvarId : FVarId) :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells (.return fvarId)
  | unreachable
      (type : Expr)
      (header :
        UnreachableHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader) :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells (.unreach type)
  | erased
      {declaration : LetDecl .impure}
      {next : Code .impure}
      (boxHeader :
        Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .erased)
      (objectType : Direct.isObjectType declaration.type = true)
      (nextReady :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells next) :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells (.let declaration next)
  | scalarConstructor
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {info : CtorInfo}
      {arguments : Array (Arg .impure)}
      (boxHeader :
        Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .ctor info arguments)
      (scalar : info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0)
      (fit : info.cidx < 2 ^ 31)
      (objectType : Direct.isObjectType declaration.type = true)
      (nextReady :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells next) :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells (.let declaration next)
  | natural
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {literal : Nat}
      (literalHeader :
        Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit (.nat literal))
      (range : literal < UInt32.size)
      (objectType : Direct.isObjectType declaration.type = true)
      (nextReady :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells next) :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells (.let declaration next)
  | scalarLiteral
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {literal : LitValue}
      (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit literal)
      (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
      (nextReady :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells next) :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells (.let declaration next)
  | box
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {sourceType : Expr}
      {valueId : FVarId}
      (includes : ScalarBoxingRuntimeLayer.Includes runtime)
      (scalarBoxHeader :
        ∀ type : Correspondence.ScalarBoxingType,
          Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
            LP64ClightContext.context runtimeHeader type)
      (boxingRefinement : Runtime.BoxingRefinement primitives)
      (littleEndian : primitives.byteOrder = .little)
      (valueShape : declaration.value = .box sourceType valueId)
      (nextReady :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells next) :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells (.let declaration next)
  | constructor
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {info : CtorInfo}
      {arguments : Array (Arg .impure)}
      (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
      (setterHeader :
        Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (valueShape : declaration.value = .ctor info arguments)
      (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
      (nextReady :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells next) :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells (.let declaration next)
  | constructorSetters
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {info : CtorInfo}
      {arguments : Array (Arg .impure)}
      (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
      (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
      (setterHeader :
        Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (setters : ScalarSetters program runtimeHeader)
      (littleEndian : primitives.byteOrder = .little)
      (valueShape : declaration.value = .ctor info arguments)
      (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
      (nextReady :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells (ScalarSetChain.strip declaration.fvarId next)) :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells (.let declaration next)
  | projection
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {index : Nat}
      {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = GeneratedMain.Clight1Execution.Layout.composites)
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (nextReady :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells next) :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells (.let declaration next)
  | unboxUInt32
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {valueId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (boxingRefinement : Runtime.BoxingRefinement primitives)
      (valueShape : declaration.value = .unbox valueId)
      (declarationType : declaration.type = ImpureType.uint32)
      (nextReady :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells next) :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells (.let declaration next)
  | call
      {declaration : LetDecl .impure}
      {next : Code .impure}
      (call : CallLet program callee.directContext callee.lowered.function functions declaration)
      (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
      (parameterTypes :
        CallParameterTypes.checkModule callee.directContext P call.name call.arguments.toList =
          true)
      (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
      (resultType : CallResultType.checkModule P call.name declaration.type = true)
      (nextReady :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells next) :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells (.let declaration next)
  | externCall
      {declaration : LetDecl .impure}
      {next : Code .impure}
      (call :
        ExternCallLet program callee.directContext callee.lowered.function functions declaration)
      (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
      (parameterTypes :
        CallParameterTypes.checkModule callee.directContext P call.name call.arguments.toList =
          true)
      (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
      (externCalls :
        ∀ arguments state finalState result,
          primitives.call call.name arguments state finalState result →
            Source.Model.Prim call.name arguments state finalState result)
      (resultType : CallResultType.checkExtern P call.name declaration.type = true)
      (nextReady :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells next) :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells (.let declaration next)
  | persistentInc
      {objectId : FVarId}
      {count : Nat}
      {check : Bool}
      {next : Code .impure}
      (nextReady :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells next) :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells (.inc objectId count check true next)
  | persistentDec
      {objectId : FVarId}
      {count : Nat}
      {check : Bool}
      {objects : Option Nat}
      {next : Code .impure}
      (decrementRefinement : LeanCodegen.Runtime.DecrementRefinement primitives)
      (nextReady :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells next) :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells (.dec objectId count check true objects next)
  | scalarIf
      {typeName : Name}
      {resultType : Expr}
      {discriminant : FVarId}
      {alternatives : List (Alt .impure)}
      (discriminantType :
        callee.directContext.localType discriminant = some ImpureType.uint8)
      (route : caseAlternativesUseSwitch alternatives = false)
      (armsReady :
        ∀ alternative ∈ alternatives,
          CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
            counted pointers cells alternative.getCode) :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  | scalarSwitch
      {typeName : Name}
      {resultType : Expr}
      {discriminant : FVarId}
      {alternatives : List (Alt .impure)}
      {discriminantType : Expr}
      (route : caseAlternativesUseSwitch alternatives = true)
      (discriminantLookup :
        callee.directContext.localType discriminant = some discriminantType)
      (uint8 : Direct.ofImpureType? discriminantType = some .uint8)
      (armsReady :
        ∀ alternative ∈ alternatives,
          CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
            counted pointers cells alternative.getCode) :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  | inc
      {objectId : FVarId}
      {count : Nat}
      {check : Bool}
      {next : Code .impure}
      (counted_eq : counted = true)
      (includes : RefCountRuntimeLayer.Includes runtime)
      (header :
        OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (small : count ≤ 0x10000)
      (nextReady :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells next) :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells (.inc objectId count check false next)
  | pap
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {functionName : Name}
      {arguments : Array (Arg .impure)}
      {info : Direct.FunctionInfo}
      {code : Name → Value}
      (counted_eq : counted = true)
      (includes : ClosureRuntimeLayer.Includes runtime)
      (header :
        PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (allocationAbsent :
        header.allocationIdentifier ∉
          (callee.lowered.function.parameters ++ callee.lowered.function.variables).map
            Prod.fst)
      (setterAbsent :
        header.setterIdentifier ∉
          (callee.lowered.function.parameters ++ callee.lowered.function.variables).map
            Prod.fst)
      (papCallee : PapLetCallee program runtime callee.directContext code functionName info)
      (partialApply :
        ∀ {values : List LeanCodegen.Runtime.Value}
          {state state' : LeanCodegen.Runtime.State} {result : LeanCodegen.Runtime.Value},
          primitives.partialApply functionName values state state' result →
            LeanCodegen.Runtime.PartialApplication functionName info.signature.params.size
              values state state' result)
      (valueShape : declaration.value = .pap functionName arguments)
      (objectResult : Direct.isObjectType declaration.type = true)
      (erasedBox :
        Arg.erased ∈ arguments.toList →
          Nonempty
            (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
      (nextReady :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells next) :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells (.let declaration next)
  | groundRead
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {name : Name}
      {info : Direct.FunctionInfo}
      {identifier : Clight.Ident}
      (member : (name, identifier) ∈ pointers)
      (valueShape : declaration.value = .fap name #[])
      (objectType : Direct.isObjectType declaration.type = true)
      (notCurrent : (callee.directContext.currentFunction == name) = false)
      (infoRequired : Direct.requireFunction callee.directContext name = .ok info)
      (callMode : info.callMode = .ordinary)
      (referenceMode : info.referenceMode ≠ .closedTerm)
      (parameters : info.signature.params = #[])
      (identifierResolution : LP64ClightContext.context.identifier info.cName = some identifier)
      (notLocal :
        identifier ∉
          (callee.lowered.function.parameters ++ callee.lowered.function.variables).map
            Prod.fst)
      (nextReady :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells next) :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells (.let declaration next)
  | onceRead
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {name : Name}
      {info : Direct.FunctionInfo}
      {onceName : String}
      {surface : Surface.CType}
      {valueType : Clight.CType}
      {ids : OnceHeaderClight.Identifiers}
      {slot cell init : Clight.Ident}
      (member : (name, declaration.type, slot, cell) ∈ cells)
      (valueShape : declaration.value = .fap name #[])
      (surfaceEmission : Direct.ofImpureType declaration.type = .ok surface)
      (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
      (readName : Direct.closedTermReadName declaration.type = some onceName)
      (notCurrent : (callee.directContext.currentFunction == name) = false)
      (infoRequired : Direct.requireFunction callee.directContext name = .ok info)
      (callMode : info.callMode = .ordinary)
      (referenceMode : info.referenceMode = .closedTerm)
      (parameters : info.signature.params = #[])
      (onceResolution : LP64ClightContext.context.identifier onceName = some ids.once)
      (cellIdentifiers : ids.cell = LP64ClightContext.onceCellIdentifiers)
      (slotResolution : LP64ClightContext.context.identifier info.cName = some slot)
      (cellResolution : LP64ClightContext.context.identifier (info.cName ++ "_once") = some cell)
      (initResolution : LP64ClightContext.context.identifier info.initName = some init)
      (notLocal :
        ∀ identifier ∈ [ids.once, slot, cell, init],
          identifier ∉
            (callee.lowered.function.parameters ++ callee.lowered.function.variables).map
              Prod.fst)
      (onceMember :
        (ids.once, .function (.internal (OnceHeaderClight.clight1TypedFunction ids valueType))) ∈
          program.input.definitions)
      (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
      (stateOffset :
        FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
          some (Offset.zero, .full))
      (initDefined : init ∈ program.input.definitions.map Prod.fst)
      (nextReady :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells next) :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells (.let declaration next)

/--
`CalleeBodyReadyAt complete program runtime projectionIds P primitives functions callee counted
pointers code` is `CalleeBodyReadyWith … counted pointers [] code`: the certified bodies with no
once read (the constructor `onceRead` asks an entry of `cells`).
-/
abbrev CalleeBodyReadyAt
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (primitives : Runtime.Primitives)
    (functions : Name → Option Clight.Function)
    (callee : GeneratedCallee program runtime)
    (counted : Bool)
    (pointers : List (Name × Clight.Ident)) :
    Code .impure → Prop :=
  CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee counted
    pointers []

namespace CalleeBodyReadyAt

export CalleeBodyReadyWith («return» unreachable erased scalarConstructor natural scalarLiteral box
  constructor constructorSetters projection unboxUInt32 call externCall persistentInc persistentDec
  scalarIf scalarSwitch inc pap groundRead onceRead)

end CalleeBodyReadyAt

/--
`CalleeBodyReady complete program runtime projectionIds P primitives functions callee code` is
`CalleeBodyReadyAt … callee false [] code`: the bodies the framed body steps cover, which have no
nonpersistent increment (the constructor `inc` asks `counted = true`), no ground read (the
constructor `groundRead` asks an entry of `pointers`) and no once read (the constructor `onceRead`
asks an entry of `cells`).
-/
def CalleeBodyReady
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (primitives : Runtime.Primitives)
    (functions : Name → Option Clight.Function)
    (callee : GeneratedCallee program runtime) :
    Code .impure → Prop :=
  CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee false []

namespace CalleeBodyReadyWith

/-- A certified body emits no join point outside its `cases` arms. -/
theorem emitJoinPoints_eq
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
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    {counted : Bool}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {code : Code .impure}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells code) :
    Direct.emitJoinPoints callee.directContext code = .ok [] := by
  induction ready with
  | «return» =>
      simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | unreachable =>
      simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | erased _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | scalarConstructor _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | natural _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | scalarLiteral _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | box _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | constructor _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | @constructorSetters declaration next _ _ _ _ _ _ _ _ _ _ nextJoins =>
      simp only [Direct.emitJoinPoints]
      rw [(ScalarSetChain.strip_chain declaration.fvarId next).emitJoinPoints_eq]
      exact nextJoins
  | projection _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | unboxUInt32 _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | call _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | externCall _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | persistentInc _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | persistentDec _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | scalarIf =>
      simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | scalarSwitch =>
      simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | inc _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | pap _ _ _ _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | groundRead _ _ _ _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | onceRead _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins

end CalleeBodyReadyWith

namespace CalleeBodyReady

export CalleeBodyReadyWith («return» unreachable erased scalarConstructor natural scalarLiteral box
  constructor constructorSetters projection unboxUInt32 call externCall persistentInc persistentDec
  scalarIf scalarSwitch)

/-- A certified body emits no join point outside its `cases` arms
(`CalleeBodyReadyWith.emitJoinPoints_eq` at `counted = false`). -/
theorem emitJoinPoints_eq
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
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    {code : Code .impure}
    (ready :
      CalleeBodyReady certified program runtime projectionIds P primitives functions callee code) :
    Direct.emitJoinPoints callee.directContext code = .ok [] :=
  CalleeBodyReadyWith.emitJoinPoints_eq ready

/-- A body certified by `CalleeBodyReady` is certified by `CalleeBodyReadyAt … true`: every
constructor but `inc` is the same at both values of `counted`. -/
theorem counted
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
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    {code : Code .impure}
    (ready :
      CalleeBodyReady certified program runtime projectionIds P primitives functions callee code) :
    CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee true []
      code := by
  induction ready with
  | «return» fvarId => exact .return fvarId
  | unreachable type header => exact .unreachable type header
  | erased a b c d _ next => exact .erased a b c d next
  | scalarConstructor a b c d e f _ next => exact .scalarConstructor a b c d e f next
  | natural a b c d e _ next => exact .natural a b c d e next
  | scalarLiteral a b c _ next => exact .scalarLiteral a b c next
  | box a b c d e _ next => exact .box a b c d e next
  | constructor a b c d _ next => exact .constructor a b c d next
  | constructorSetters a b c d e f g _ next => exact .constructorSetters a b c d e f g next
  | projection a b c d e _ next => exact .projection a b c d e next
  | unboxUInt32 a b c d e _ next => exact .unboxUInt32 a b c d e next
  | call a b c d e _ next => exact .call a b c d e next
  | externCall a b c d e f _ next => exact .externCall a b c d e f next
  | persistentInc _ next => exact .persistentInc next
  | persistentDec a _ next => exact .persistentDec a next
  | scalarIf a b _ arms => exact .scalarIf a b arms
  | scalarSwitch a b c _ arms => exact .scalarSwitch a b c arms
  | inc counted_eq => exact absurd counted_eq Bool.false_ne_true
  | pap counted_eq => exact absurd counted_eq Bool.false_ne_true
  | groundRead member => cases member
  | onceRead member => cases member

end CalleeBodyReady

end LeanCodegen.CompCert.V318.Concrete.Runtime

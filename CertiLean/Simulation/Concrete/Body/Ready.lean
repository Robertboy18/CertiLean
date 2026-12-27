/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.Callee
public import CertiLean.Simulation.Concrete.Call.Let
public import CertiLean.Simulation.Concrete.Call.PresentedPrimitive
public import CertiLean.Simulation.Concrete.Closure.LetStep
public import CertiLean.Simulation.Concrete.Data.DecExternalCalls
public import CertiLean.Simulation.Concrete.Data.ScalarSetInternal
public import CertiLean.Simulation.Concrete.Data.Unbox
public import CertiLean.Simulation.Concrete.SelfTail.BufferedCallee
public import CertiLean.Simulation.Concrete.SelfTail.Let
public import CertiLean.Source.Claim.ArrayCall
public import CertiLean.Source.Claim.CallFamily
public import CertiLean.Source.Claim.ExactCall
public import CertiLean.Source.Claim.NatCall

import all Lean.Compiler.LCNF.Basic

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
* `unboxUInt32`, a `let` of `unbox y` at type `UInt32`: `LocatedRecursiveWith.unboxLet`;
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
  of `CalleeBodyReadyWith`: `LocatedRecursiveWith.onceReadLet`;
* `arrayCall`, a `let` of the call of an operation of the `Array` table (`ErasedExternCallLet`):
  at primitives with no call of its name it has no source run (`LocatedRecursiveWith.of_stuckCall`);
  the route at the primitives with the `Array` calls is
  `CalleeBodyReadyWith.framedLocatedRecursive_at`;
* `natCall`, `exactCall` and `runtimeCall`, a `let` of the call of an operation of the `Nat` table or of an exact
  quotient (`ErasedExternCallLet`): at primitives with no call of its name it has no source run
  (`LocatedRecursiveWith.of_stuckCall`), as for `arrayCall`;
* `selfTail`, a self tail call (`SelfTailSite`), only at `tails = true`:
  `JoinedCallee.selfTailFramed`, under the restarts of the self tail calls at `_start`.
* `scalarGroundRead`, a `let` of a static of the table `pointers` read by value at the IR type of
  its signature, scalar types included: `LocatedRecursiveWith.scalarGroundReadLet`.
* `selfTailBuffered`, a self tail call whose arguments the emitter saves in temporaries
  (`SelfTailBufferedSite`), only at `tails = true`: `JoinedCallee.selfTailBufferedFramed`,
  under the restarts of the self tail calls at `_start`.
* `checkedDec`, at `counted = true`, the checked nonpersistent decrement `dec x 1 true false` of
  count `1`, lowered to the header's `lean_dec`, only at `drops = true`: the step that frees an
  object of count `1` needs facts of the heap that `x` reads (`countedDecIds`: the locals of the
  nonpersistent decrements of a body, in every arm), so the routes that run without them fix
  `drops = false`.

`CalleeBodyReadyAt` is `CalleeBodyReadyWith` with no once read, no self tail call and no checked
decrement.

The shape facts of each constructor are decided by the kernel (`rfl`, `decide`). A call let has
variable arguments with the parameter types of the callee, by the Boolean check
`CallParameterTypes.checkModule`, and the result type of the callee, by the Boolean check
`CallResultType.checkModule` (`CallResultType.checkExtern` for an extern), from which the
simulation derives that every closed call returns a value of the `let`'s type
(`CallResultType.of_checkModule`, `CallResultType.of_checkExtern` in `Call/Let.lean`).

`CalleeBodyReady.emitJoinPoints_eq`: a certified body emits no join point outside its `cases`
arms. The simulation of a certified body is in `Body/Callee.lean`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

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
  only when `(g, identifier)` is an entry of the table `pointers` and the signature of `g` is at an
  object type; its step is `LocatedRecursiveWith.groundReadLet`, which reads the pointer that the
  static of `identifier` holds;
* `onceRead`, a `let` of a closed term `c` (`fap c #[]`) at an IR type whose closed-term read is
  the once function `once` (`EmitC.Direct.closedTermReadName`: `lean_obj_once` at the object
  types, `lean_uint8_once` to `lean_usize_once`, `lean_float32_once` and `lean_float_once` at the
  scalar types) that is not the current function, an ordinary declaration with no parameter whose
  reference mode is `closedTerm`, only when `(c, type, slot, cell)` is an entry of the table
  `cells`, with the identifiers of `c`, `c_once`, `_init_c` and `once` (none of them a local of the
  function), a program that defines `once` as its Clight1 body at the slot type and defines
  `_init_c`, and the cell layout with `state` at offset zero; its step is
  `LocatedRecursiveWith.onceReadLet`, the warm path of the once read;
* `arrayCall`, a `let` of the full application of a standard extern (`ErasedExternCallLet`) whose
  name is that of an operation `op` of the `Array` table (`Source.Model.ArrayOp`) and whose C name
  is `op.symbol`, that is not a self tail call, whose name no declaration of `P` has and has no call
  in `primitives` (the calls of the table are added by `Primitives.withArrayCalls`), whose callee
  drops exactly the parameters that `op.dropped` marks (`Source.Model.ArrayOp.dropped`: the
  erased type of an `Array` extern), with variable arguments at the present parameters, and every
  step of `op` returns a value of the `let`'s type;
* `selfTail`, a self tail call `let r := f args; return r` of the current function as the
  emitter lowers it, to an assignment of the changed parameters and a jump to `_start`
  (`SelfTailSite`), only when `tails = true`, with the box header certificate of the runtime
  header;
* `scalarGroundRead`, a `let` of a closed constant `g` (`fap g #[]`) at an IR type that emits as
  `surface` and lowers to `valueType` (scalar types included), of the module, that is not the
  current function, an ordinary declaration with no parameter in the `ordinary` reference mode
  whose signature is at the IR type of the `let` and whose C name resolves to an identifier that
  is not a local of the function, only when `(g, identifier)` is an entry of the table `pointers`;
  its step is `LocatedRecursiveWith.scalarGroundReadLet`, which reads the C value of the IR type
  that the global of `identifier` holds;
* `rowCall`, a `let` of a full application whose callee `functions` maps (`CallLet`), that is not
  a self tail call, whose name no declaration of `P` has, with variable arguments, and every call
  of the name in `primitives` with the `Array` calls (`Primitives.withArrayCalls`) returns a value
  of the `let`'s type (the calls of a contract callee table, whose result types are those of its
  rows);
* `selfTailBuffered`, a self tail call `let r := f args; return r` of the current function whose
  in-order assignments would overwrite a parameter that a later argument reads, as the emitter
  lowers it, to a block that saves the changed arguments in temporaries and copies them into the
  parameters, and a jump to `_start` (`SelfTailBufferedSite`), only when `tails = true`;
* `isShared`, at `counted = true`, a `let c : UInt8 := isShared x` under the header's
  `lean_is_exclusive` chain at data identifiers whose projection identifiers are `projectionIds`
  (`LocatedEntryRelation.countedIsSharedLetRecursive`);
* `setTag`, at `counted = true`, a `setTag x i` lowered to the header's `lean_ctor_set_tag`
  declaration under the scalar-setter layer (`LocatedEntryRelation.countedSetTagRecursive`);
* `objectSet`, at `counted = true`, an `oset x[i] := y` of a local or erased `y` lowered to the
  header's `lean_ctor_set` declaration under the constructor layer
  (`LocatedEntryRelation.countedObjectSetRecursive`,
  `LocatedEntryRelation.countedErasedObjectSetRecursive`);
* `unboxNarrow`, a `let` of `unbox y` at type `UInt8` or `UInt16` (`NarrowUnbox`), read back
  through `lean_unbox` and a narrowing assignment: `LocatedRecursiveWith.unboxLet` at
  `ScalarUnbox.narrow`;
* `checkedDec`, at `counted = true` and only when `drops = true`, a checked decrement
  `dec x 1 true false` lowered to the header's `lean_dec` at the release identifiers `ids` under
  the reference-count layer and the `lean_is_scalar` layer
  (`LocatedEntryRelation.countedCheckedDecMpzRecursiveWith`);
* `ordinaryMemberCall`, a `let` of the full application of a declaration of `P` whose C function
  takes the arguments at the parameters that are not void (`OrdinaryCallLet`), that is not a self
  tail call, whose name `functions` maps to the internal C function of the call, with the parameter
  and result types of the declarations of `P`, variable arguments at the parameters that are not
  void, and the void parameters of the call at every declaration of `P` of that name, in the body
  of a declaration whose name is the name of a declaration of `P` and not the called name; its
  step is `LocatedRecursiveWith.ordinaryCallLetAt`, from the
  calls that refine from the arguments that the C functions take (`CallsRefineEntries`);

* `apply`, only at `applies = true`, a `let` of the application of a closure to 1 to
  `closureMaxArgs` arguments, variables or erased, at an object type, with the header certificate
  of `lean_apply_n`; its step is `LocatedRecursiveWith.applyLet` (`Closure/ApplyNode.lean`), at an
  invariant that holds the closure blocks of the source heap;

where every `next` is certified at the same `counted`, `pointers`, `cells`, `tails`, `drops` and
`applies`. `CalleeBodyReadyWith` is `BodyReadyWith` at `applies = false`.
`CalleeBodyReadyAt` is `CalleeBodyReadyWith` with no once read (`cells = []`), no self tail
call (`tails = false`) and no checked decrement (`drops = false`), and `CalleeBodyReady` is
`CalleeBodyReadyAt` at `counted = false` and `pointers = []`.
-/
inductive BodyReadyWith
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
    (callee : JoinedCallee program runtime)
    (counted : Bool)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (tails : Bool)
    (drops : Bool)
    (applies : Bool) :
    Code .impure → Prop where
  | return (fvarId : FVarId) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.return fvarId)
  | unreachable
      (type : Expr)
      (header :
        UnreachableHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.unreach type)
  | erased
      {declaration : LetDecl .impure}
      {next : Code .impure}
      (boxHeader :
        Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .erased)
      (objectType : Direct.isObjectType declaration.type = true)
      (nextReady :
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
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
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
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
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
  | scalarLiteral
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {literal : LitValue}
      (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit literal)
      (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
      (nextReady :
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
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
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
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
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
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
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies (ScalarSetChain.strip declaration.fvarId next)) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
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
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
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
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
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
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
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
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
  | persistentInc
      {objectId : FVarId}
      {count : Nat}
      {check : Bool}
      {next : Code .impure}
      (nextReady :
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.inc objectId count check true next)
  | persistentDec
      {objectId : FVarId}
      {count : Nat}
      {check : Bool}
      {objects : Option Nat}
      {next : Code .impure}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (nextReady :
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.dec objectId count check true objects next)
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
          BodyReadyWith certified program runtime projectionIds P primitives functions callee
            counted pointers cells tails drops applies alternative.getCode) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies
          (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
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
          BodyReadyWith certified program runtime projectionIds P primitives functions callee
            counted pointers cells tails drops applies alternative.getCode) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies
          (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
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
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.inc objectId count check false next)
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
        ∀ {values : List CertiLean.Runtime.Value}
          {state state' : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          primitives.partialApply functionName values state state' result →
            CertiLean.Runtime.PartialApplication functionName info.signature.params.size
              values state state' result)
      (valueShape : declaration.value = .pap functionName arguments)
      (objectResult : Direct.isObjectType declaration.type = true)
      (erasedBox :
        Arg.erased ∈ arguments.toList →
          Nonempty
            (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
      (nextReady :
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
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
      (signatureObject : Direct.isObjectType info.signature.type = true)
      (identifierResolution : LP64ClightContext.context.identifier info.cName = some identifier)
      (notLocal :
        identifier ∉
          (callee.lowered.function.parameters ++ callee.lowered.function.variables).map
            Prod.fst)
      (nextReady :
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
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
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
  | arrayCall
      {declaration : LetDecl .impure}
      {next : Code .impure}
      (op : Source.Model.ArrayOp)
      (call : ErasedExternCallLet program callee.directContext callee.lowered.function declaration)
      (named : call.name = op.name)
      (symbol : call.cName = op.symbol)
      (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
      (outside : ∀ d ∈ P, d.name ≠ call.name)
      (stuck :
        ∀ arguments state finalState result,
          ¬ primitives.call call.name arguments state finalState result)
      (dropped : call.parameters.map DroppedParameter = op.dropped)
      (variables :
        ∀ argument ∈ presentEntries DroppedParameter call.parameters call.arguments.toList,
          argument ≠ .erased)
      (resultTyped :
        ∀ arguments state finalState result,
          op.Step arguments state finalState result →
            GeneratedValueType result declaration.type)
      (nextReady :
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
  | selfTail {declaration : LetDecl .impure} {next : Code .impure}
      (allowed : tails = true)
      (site : SelfTailSite callee.directContext declaration next)
      (header :
        Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
  | scalarGroundRead
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {name : Name}
      {info : Direct.FunctionInfo}
      {identifier : Clight.Ident}
      {surface : Surface.CType}
      {valueType : Clight.CType}
      (member : (name, identifier) ∈ pointers)
      (valueShape : declaration.value = .fap name #[])
      (surfaceEmission : Direct.ofImpureType declaration.type = .ok surface)
      (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
      (notCurrent : (callee.directContext.currentFunction == name) = false)
      (infoRequired : Direct.requireFunction callee.directContext name = .ok info)
      (callMode : info.callMode = .ordinary)
      (referenceMode : info.referenceMode = .ordinary)
      (parameters : info.signature.params = #[])
      (signature : info.signature.type = declaration.type)
      (identifierResolution : LP64ClightContext.context.identifier info.cName = some identifier)
      (notLocal :
        identifier ∉
          (callee.lowered.function.parameters ++ callee.lowered.function.variables).map
            Prod.fst)
      (nextReady :
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
  | rowCall
      {declaration : LetDecl .impure}
      {next : Code .impure}
      (call : CallLet program callee.directContext callee.lowered.function functions declaration)
      (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
      (outside : ∀ d ∈ P, d.name ≠ call.name)
      (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
      (resultTyped :
        ∀ arguments state finalState result,
          primitives.withArrayCalls.call call.name arguments state finalState result →
            GeneratedValueType result declaration.type)
      (nextReady :
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
  | selfTailBuffered {declaration : LetDecl .impure} {next : Code .impure}
      (allowed : tails = true)
      (site : SelfTailBufferedSite callee.directContext declaration next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
  /-- `let c : UInt8 := isShared x; next` at `counted = true`, under the `lean_is_exclusive`
  chain of the header at data identifiers `ids` whose projection identifiers are
  `projectionIds`. -/
  | isShared
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {valueId : FVarId}
      (counted_eq : counted = true)
      (ids : GeneratedMain.DataRuntimeHeaderClight.Identifiers)
      (projectionIds_eq : projectionIds = ids.release.projection)
      (exclusive :
        GeneratedMain.DataRuntimeHeaderClight.ExclusiveBoundaryCertificate
          LP64ClightContext.context runtimeHeader
          (GeneratedMain.DataRuntimeHeaderClight.exclusiveIdentifiers ids))
      (objectLayout :
        program.composites ids.release.projection.objectComposite =
          some ids.release.projection.objectLayout)
      (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
      (valueShape : declaration.value = .isShared valueId)
      (declarationType : declaration.type = ImpureType.uint8)
      (nextReady :
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
  /-- `setTag x i; next` at `counted = true`, the call `lean_ctor_set_tag(x, i)` of the
  header's declaration under the scalar-setter layer. -/
  | setTag
      {objectId : FVarId}
      {tag : Nat}
      {next : Code .impure}
      (counted_eq : counted = true)
      (includes : ScalarSetRuntimeLayer.Includes runtime program)
      (header :
        SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (nextReady :
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.setTag objectId tag next)
  /-- `oset x[i] := y; next` at `counted = true`, for a local or erased `y`, the call
  `lean_ctor_set(x, i, y)` of the header's declaration under the constructor layer. -/
  | objectSet
      {objectId : FVarId}
      {index : Nat}
      {value : Arg .impure}
      {next : Code .impure}
      (counted_eq : counted = true)
      (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
      (header :
        Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (nextReady :
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.oset objectId index value next)
  /-- `let y := unbox x; next` at the type `UInt8` or `UInt16` (`NarrowUnbox`), which the emitter
  reads back through `lean_unbox` into a `size_t` temporary and a narrowing assignment. -/
  | unboxNarrow
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {valueId : FVarId}
      {surface : Surface.CType}
      {size : Clight.IntSize}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (boxingRefinement : Runtime.BoxingRefinement primitives)
      (valueShape : declaration.value = .unbox valueId)
      (narrow : NarrowUnbox declaration.type surface size)
      (nextReady :
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
  /-- `dec x; next` at `drops = true` and `counted = true`, the checked nonpersistent decrement of
  count `1` (`dec x 1 true false`), the call `lean_dec(x)` of the header's release declarations at
  the identifiers `ids`, whose projection identifiers are `projectionIds` and whose object composite
  has their layout, on a runtime `IsScalarRuntimeLayer.extend base` with the reference-count
  layer, at primitives whose decrement is the concrete reference decrement. -/
  | checkedDec
      {objectId : FVarId}
      {next : Code .impure}
      {base : Runtime.Interface}
      {ids : CtorReleaseHeaderClight.Identifiers}
      (allowed : drops = true)
      (counted_eq : counted = true)
      (runtime_eq : runtime = IsScalarRuntimeLayer.extend base)
      (includes : RefCountRuntimeLayer.Includes runtime)
      (release :
        GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
          LP64ClightContext.context runtimeHeader ids)
      (projectionIds_eq : projectionIds = ids.projection)
      (objectLayout :
        program.composites ids.projection.objectComposite =
          some ids.projection.objectLayout)
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (nextReady :
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.dec objectId 1 true false none next)
  /-- A checked decrement in a unit defining `lean_dec` but leaving the
  heap helper external. The scalar body has its own identifiers. No
  projection helper of the caller is used to read the count. -/
  | mixedDec
      {objectId : FVarId}
      {next : Code .impure}
      {base : Runtime.Interface}
      {ids : CtorReleaseHeaderClight.Identifiers}
      (allowed : drops = true)
      (counted_eq : counted = true)
      (runtime_eq : runtime = IsScalarRuntimeLayer.extend base)
      (includes : RefCountRuntimeLayer.Includes runtime)
      (site : DecRef.CheckedSite program ids)
      (helper : DecRef.ExternalHeader program ids)
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (nextReady :
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.dec objectId 1 true false none next)
  /-- `dec x; next` at `drops = true` and `counted = true`, the nonpersistent decrement of count
  `1` (`dec x 1 check false`, checked or not) by the call `lean_dec(x)` or `lean_dec_ref(x)` of the
  runtime header's decrement declarations, on a runtime with the reference-count layer, at
  primitives whose decrement is the concrete reference decrement. -/
  | externalDec
      {objectId : FVarId}
      {check : Bool}
      {next : Code .impure}
      (allowed : drops = true)
      (counted_eq : counted = true)
      (includes : RefCountRuntimeLayer.Includes runtime)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (nextReady :
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.dec objectId 1 check false none next)
  /-- `let x := f args; next` of a declaration `f` of `P` at its void parameters: an ordinary call
  whose C function takes the arguments at the parameters that are not void (`OrdinaryCallLet`), at
  the internal C function that `functions` maps `f` to, where every declaration of `P` named `f`
  has the void parameters of the call, in the body of a declaration whose name is the name of a
  declaration of `P` (`caller`) and is not `f` (`other`). -/
  | ordinaryMemberCall
      {declaration : LetDecl .impure}
      {next : Code .impure}
      (call : OrdinaryCallLet program callee.directContext callee.lowered.function declaration)
      {function : Clight.Function}
      (found : functions call.name = some function)
      (internal : call.fundef = .internal function)
      (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
      (parameterTypes :
        CallParameterTypes.checkModule callee.directContext P call.name call.arguments.toList =
          true)
      (variables :
        ∀ argument ∈ nonvoidEntries call.parameters call.arguments.toList, argument ≠ .erased)
      (declared : ∃ d ∈ P, d.name = call.name)
      (mask :
        ∀ d ∈ P, d.name = call.name →
          d.params.toList.map (fun parameter => parameter.type.isVoid) =
            call.parameters.map fun parameter => parameter.type.isVoid)
      (resultType : CallResultType.checkModule P call.name declaration.type = true)
      (caller : ∃ d ∈ P, d.name = callee.declaration.name)
      (other : call.name ≠ callee.declaration.name)
      (nextReady :
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
  /-- `let y := f xs; next`, a `let` of the full application of a standard extern
  (`ErasedExternCallLet`) whose name is that of an operation `op` of the table of the exported
  `Nat` runtime functions (`Source.Model.NatCallOp`) and whose C name is `op.symbol`, that is not
  a self tail call, whose name no declaration of `P` has and has no call in `primitives` (the calls
  of the table are added by `Primitives.withNatCalls`), whose callee drops no parameter, with
  variable arguments, and every step of `op` returns a value of the `let`'s type. -/
  | natCall
      {declaration : LetDecl .impure}
      {next : Code .impure}
      (op : Source.Model.NatCallOp)
      (call : ErasedExternCallLet program callee.directContext callee.lowered.function declaration)
      (named : call.name = op.name)
      (symbol : call.cName = op.symbol)
      (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
      (outside : ∀ d ∈ P, d.name ≠ call.name)
      (stuck :
        ∀ arguments state finalState result,
          ¬ primitives.call call.name arguments state finalState result)
      (present : ∀ parameter ∈ call.parameters, DroppedParameter parameter = false)
      (variables :
        ∀ argument ∈ presentEntries DroppedParameter call.parameters call.arguments.toList,
          argument ≠ .erased)
      (resultTyped :
        ∀ arguments state finalState result,
          op.Step arguments state finalState result →
            GeneratedValueType result declaration.type)
      (nextReady :
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
  /-- `let y := f xs; next`, a `let` of the full application of a standard extern
  (`ErasedExternCallLet`) whose name is that of an exact quotient `op` (`Source.Model.ExactOp`)
  and whose C name is `op.symbol`, that is not a self tail call, whose name no declaration of `P`
  has and has no call in `primitives` (the calls of the table are added by
  `Primitives.withTable Source.Model.ExactOp.table`), whose callee drops exactly the parameters that
  `op.dropped` marks (the erased proof of `b ∣ a`), with variable arguments at the present
  parameters, and every step of `op` returns a value of the `let`'s type. -/
  | exactCall
      {declaration : LetDecl .impure}
      {next : Code .impure}
      (op : Source.Model.ExactOp)
      (call : ErasedExternCallLet program callee.directContext callee.lowered.function declaration)
      (named : call.name = op.name)
      (symbol : call.cName = op.symbol)
      (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
      (outside : ∀ d ∈ P, d.name ≠ call.name)
      (stuck :
        ∀ arguments state finalState result,
          ¬ primitives.call call.name arguments state finalState result)
      (dropped : call.parameters.map DroppedParameter = op.dropped)
      (variables :
        ∀ argument ∈ presentEntries DroppedParameter call.parameters call.arguments.toList,
          argument ≠ .erased)
      (resultTyped :
        ∀ arguments state finalState result,
          op.Step arguments state finalState result →
            GeneratedValueType result declaration.type)
      (nextReady :
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
  /-- A defined primitive at its actual erased-extern presentation, in counted bodies with
  drops. The semantic witness proves the call and its frame; this is not a stuck-call case. -/
  | presentedPrimitiveCall
      {declaration : LetDecl .impure} {next : Code .impure}
      (allowed : drops = true) (counted_eq : counted = true)
      (call : ErasedExternCallLet program callee.directContext callee.lowered.function declaration)
      (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
      (outside : ∀ d ∈ P, d.name ≠ call.name)
      (variables : ∀ argument ∈
        presentEntries DroppedParameter call.parameters call.arguments.toList,
        argument ≠ .erased)
      (semantic : PresentedPrimitiveCall (runtime := runtime) projectionIds P primitives call)
      (nextReady :
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
  /-- A standard extern with the C name, erased-argument mask and result type of
  the selected runtime operation. Its name must be absent from both the module and
  the primitive calls. The table supplies the actual source step. The certificate does not depend on
  the answers of the foreign calls: the result has the type of the `let` for every relation `gives`. -/
  | runtimeCall
      {declaration : LetDecl .impure}
      {next : Code .impure}
      (row : Source.Model.FamilyOp)
      (call : ErasedExternCallLet program callee.directContext callee.lowered.function declaration)
      (named : call.name = row.kind.name row.op)
      (symbol : call.cName = row.kind.symbol row.op)
      (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
      (outside : ∀ d ∈ P, d.name ≠ call.name)
      (stuck :
        ∀ arguments state finalState result,
          ¬ primitives.call call.name arguments state finalState result)
      (dropped : call.parameters.map DroppedParameter = row.kind.dropped row.op)
      (variables :
        ∀ argument ∈ presentEntries DroppedParameter call.parameters call.arguments.toList,
          argument ≠ .erased)
      (resultTyped :
        ∀ gives arguments state finalState result,
          row.kind.Step gives row.op arguments state finalState result →
            GeneratedValueType result declaration.type)
      (nextReady :
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)
  /-- `let x := f y₁ … yₙ; next` at `applies = true`, the saturating application of a closure to
  `1 ≤ n ≤ closureMaxArgs` arguments, variables or erased, at an object type: the call of
  `lean_apply_n` of the runtime header, with the header of `lean_box` when an argument is
  erased. -/
  | apply
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {closure : FVarId}
      {arguments : Array (Arg .impure)}
      {arity : ClosureApplicationHeaderClight.FixedArity}
      (allowed : applies = true)
      (header :
        ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader arity)
      (value_eq : declaration.value = .fvar closure arguments)
      (size_eq : arguments.size = arity.value)
      (objectType : Direct.ofImpureType declaration.type = .ok Surface.CType.leanObjectPointer)
      (bounded : arguments.size ≤ callee.directContext.closureMaxArgs)
      (argumentTypes :
        CallArgumentTypes callee.directContext (.fvar closure :: arguments.toList)
          (List.replicate (arity.value + 1)
            (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
      (erasedBox :
        Arg.erased ∈ arguments.toList →
          Nonempty
            (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
      (nextReady :
        BodyReadyWith certified program runtime projectionIds P primitives functions callee
          counted pointers cells tails drops applies next) :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies (.let declaration next)

/--
`CalleeBodyReadyWith … counted pointers cells tails drops code` is `BodyReadyWith … counted pointers
cells tails drops false code`: the certified bodies without a closure application (the constructor
`apply` asks `applies = true`).
-/
abbrev CalleeBodyReadyWith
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
    (callee : JoinedCallee program runtime)
    (counted : Bool)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (tails : Bool)
    (drops : Bool) :
    Code .impure → Prop :=
  BodyReadyWith certified program runtime projectionIds P primitives functions callee counted
    pointers cells tails drops false

/--
`CalleeBodyReadyAt complete program runtime projectionIds P primitives functions callee counted
pointers code` is `CalleeBodyReadyWith … counted pointers [] false false code`: the certified
bodies with no once read (the constructor `onceRead` asks an entry of `cells`), no self tail call
(the constructor `selfTail` asks `tails = true`) and no checked decrement (the constructor
`checkedDec` asks `drops = true`).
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
    pointers [] false false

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

namespace BodyReadyWith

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
    {callee : JoinedCallee program runtime}
    {counted : Bool}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {tails drops applies : Bool}
    {code : Code .impure}
    (ready :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies code) :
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
  | groundRead _ _ _ _ _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | onceRead _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | arrayCall _ _ _ _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | selfTail _ site =>
      rw [(isTailCall_decompose site.selected).next_eq]
      simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | scalarGroundRead _ _ _ _ _ _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | rowCall _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | selfTailBuffered _ site =>
      rw [(isTailCall_decompose site.selected).next_eq]
      simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | isShared _ _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | setTag _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | objectSet _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | unboxNarrow _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | checkedDec _ _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | mixedDec _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | externalDec _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | ordinaryMemberCall _ _ _ _ _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | natCall _ _ _ _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | exactCall _ _ _ _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | presentedPrimitiveCall _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | runtimeCall _ _ _ _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | apply _ _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins

end BodyReadyWith

namespace CalleeBodyReady

section EmitJoinPointsEq

variable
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

include moduleName declarationNames output resolved runtimeBoundary runtimeHeader main certified
    program runtime projectionIds P primitives functions callee code

/-- A certified body emits no join point outside its `cases` arms
(`BodyReadyWith.emitJoinPoints_eq` at `counted = false`). -/
theorem emitJoinPoints_eq
    (ready :
      CalleeBodyReady certified program runtime projectionIds P primitives functions callee code) :
    Direct.emitJoinPoints callee.directContext code = .ok [] :=
  BodyReadyWith.emitJoinPoints_eq ready

/-- A body certified by `CalleeBodyReady` is certified by `CalleeBodyReadyAt … true`: every
constructor but `inc` is the same at both values of `counted`. -/
theorem counted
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
  | arrayCall a b c d e f g h i j _ next => exact .arrayCall a b c d e f g h i j next
  | selfTail allowed => exact absurd allowed Bool.false_ne_true
  | scalarGroundRead member => cases member
  | rowCall a b c d e _ next => exact .rowCall a b c d e next
  | selfTailBuffered allowed => exact absurd allowed Bool.false_ne_true
  | isShared counted_eq => exact absurd counted_eq Bool.false_ne_true
  | setTag counted_eq => exact absurd counted_eq Bool.false_ne_true
  | objectSet counted_eq => exact absurd counted_eq Bool.false_ne_true
  | unboxNarrow a b c d e _ next => exact .unboxNarrow a b c d e next
  | checkedDec allowed => exact absurd allowed Bool.false_ne_true
  | mixedDec allowed | externalDec allowed | apply allowed =>
      exact absurd allowed Bool.false_ne_true
  | ordinaryMemberCall a b c d e f g h i j k _ next =>
      exact .ordinaryMemberCall a b c d e f g h i j k next
  | natCall a b c d e f g h i j _ next => exact .natCall a b c d e f g h i j next
  | exactCall a b c d e f g h i j _ next => exact .exactCall a b c d e f g h i j next
  | presentedPrimitiveCall allowed => exact absurd allowed Bool.false_ne_true
  | runtimeCall a b c d e f g h i j _ next => exact .runtimeCall a b c d e f g h i j next

end EmitJoinPointsEq

end CalleeBodyReady

/-- **A call with no call step has no source run.** The `let` of the full application of a name
that has no call in `primitives` has no source execution, so `LocatedRecursiveWith` holds for it
at every frame, invariant, result relation and list of entry premises. -/
theorem LocatedRecursiveWith.of_stuckCall
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {entryPremises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {declaration : LetDecl .impure} {next : Code .impure} {name : Name}
    {arguments : Array (Arg .impure)}
    (value_eq : declaration.value = .fap name arguments)
    (stuck :
      ∀ values state finalState result, ¬ primitives.call name values state finalState result) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.let declaration next) clightTail root entryPremises :=
  LocatedRecursiveWith.append_entryPremises (entryPremises := []) entryPremises <|
    LocatedRecursiveWith.intro fun _ _ _ _ _ _ execution => by
      obtain ⟨_, _, evaluation, _⟩ := (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [value_eq] at evaluation
      obtain ⟨_, _, called⟩ := Source.evalLet_fap_inv evaluation
      exact (stuck _ _ _ _ called).elim

mutual

/-- `countedDecIds code`: the locals of the nonpersistent decrements `dec x n c false` of `code`,
in order, through every `cases` arm, join point and local function. -/
def countedDecIds : Code .impure → List FVarId
  | .dec objectId _ _ persistent _ next _ =>
      (if persistent then [] else [objectId]) ++ countedDecIds next
  | .let _ next | .inc _ _ _ _ next _ | .sset _ _ _ _ _ next _ | .uset _ _ _ next _
  | .oset _ _ _ next _ | .setTag _ _ next _ | .del _ next _ => countedDecIds next
  | .fun ⟨_, _, _, _, value⟩ next _ | .jp ⟨_, _, _, _, value⟩ next =>
      countedDecIds value ++ countedDecIds next
  | .cases (.mk _ _ _ ⟨alternatives⟩) => countedDecIdsList alternatives
  | .jmp .. | .return _ | .unreach _ => []

/-- `countedDecIdsList alternatives`: `countedDecIds` of the arms of `alternatives`, in order. -/
def countedDecIdsList : List (Alt .impure) → List FVarId
  | [] => []
  | .alt _ _ code _ :: alternatives => countedDecIds code ++ countedDecIdsList alternatives
  | .ctorAlt _ code _ :: alternatives => countedDecIds code ++ countedDecIdsList alternatives
  | .default code :: alternatives => countedDecIds code ++ countedDecIdsList alternatives

end

/-- The code after the front chain of scalar setters on `target` (`ScalarSetChain.strip`) has
the nonpersistent decrements of the whole code. -/
theorem countedDecIds_strip (target : FVarId) :
    ∀ code : Code .impure, countedDecIds (ScalarSetChain.strip target code) = countedDecIds code
  | .sset _ _ _ _ _ next _ => by
      simp only [ScalarSetChain.strip]
      split
      · exact countedDecIds_strip target next
      · rfl
  | .uset _ _ _ next _ => by
      simp only [ScalarSetChain.strip]
      split
      · exact countedDecIds_strip target next
      · rfl
  | .let .. | .fun .. | .jp .. | .jmp .. | .cases .. | .return .. | .unreach .. | .oset ..
  | .setTag .. | .inc .. | .dec .. | .del .. => rfl

/-- The nonpersistent decrements of the arm of an alternative of a list are among those of the
list (`countedDecIdsList`). -/
theorem mem_countedDecIdsList :
    ∀ {alternatives : List (Alt .impure)} {alternative : Alt .impure} {objectId : FVarId},
      alternative ∈ alternatives → objectId ∈ countedDecIds alternative.getCode →
        objectId ∈ countedDecIdsList alternatives
  | [], _, _, member, _ => nomatch member
  | head :: tail, alternative, _, member, found => by
      rcases List.mem_cons.1 member with rfl | inTail
      · cases alternative <;> exact List.mem_append_left _ found
      · cases head <;> exact List.mem_append_right _ (mem_countedDecIdsList inTail found)

end CertiLean.CompCert.V318.Concrete.Runtime

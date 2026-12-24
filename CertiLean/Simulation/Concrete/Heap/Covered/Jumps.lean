/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.Counted.ScalarProj
import CertiLean.Simulation.Concrete.Heap.Covered.JoinEntry
import CertiLean.Simulation.Concrete.Heap.Covered.Joins
import CertiLean.Simulation.Concrete.Heap.ScalarHeapKeeps

/-!
# Covered bodies whose reset blocks jump to enclosing join points

Lean's reset and reuse expansion of a function whose result is built from several updated fields
declares the join points of the later fields first, then runs the reset block of the first field,
whose reuse tail and delete body end in a jump to such a join point instead of a return.

`CoveredJumpsReady … ownedAt roomAt env headroom fact code`: `code` is a `CoveredJoinsReadyWith`
body, a jump to a join point of the join environment `env`, a join declaration before a ready
continuation, the reset block with two join points of `CoveredJoinsReadyWith.resetArms` whose
reuse tail and delete body are again `CoveredJumpsReady` at `env`, or one of the steps that may
come before a jump: a field read, a nonpersistent `inc` or single `dec`, a `cases` on a byte, a
scalar literal `let`, and a constructor `let` with its front chain of stores before a code that
emits no join point, each with a fact transport, or a body ready at a weaker fact.

* `CoveredJumpsReady.countedReturnRecursive`: the counted simulation from `headroom` to
  `finalHeadroom` (`CountedReturnRecursive`) at `fact`, under join bodies of `env` simulated at the
  covered facts of their owned locals (`CountedJoinBodies`) and every source join environment that
  extends `env`, before every Clight tail that is empty when `code` emits no join point.
* `CoveredJumpsReady.countedReturnRecursiveWith`: the same simulation under a further entry premise
  `extra` of the body and of every join body, when `extra` survives the steps outside the covered
  bodies (`CoveredJumpsKeeps`), for a body that may also read scalar fields (`CoveredJumpsReadyAt`
  at `scalarReads = true`, its `scalarProjection` steps) when `extra` gives the scalar heap
  relation `ScalarHeapReady`. A covered body does not need `extra`: its simulation is the one of
  `CoveredJoinsReady.countedReturnRecursive` under fewer entry premises. The first theorem is its
  case at the trivial premise (`CoveredJumpsKeeps.trivial`) with no scalar field read
  (`CoveredJumpsReady`, the case `scalarReads = false`).
* `CoveredJumpsReadyAt.countedReturnRecursiveScalar`: the simulation of a body with scalar field
  reads, whose reset blocks allocate only constructors with no `size_t` field and fewer than eight
  scalar bytes, under the further entry premise `ScalarHeapReady`, when no name has a signature,
  through the laws `CoveredJumpsKeeps.scalarHeap`.

It holds for every program, frame, join environment, map of owned locals, map of rooms, headroom,
fact and lexical root.
-/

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
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.GeneratedMain
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}

/-- `CoveredJumpsReadyAt … returnType caller signatures frame finalHeadroom resetCalls scalarReads
ownedAt roomAt env headroom fact code`: `code` is ready from `headroom` at `fact` with jumps to the
join points of the join environment `env`, each join point `j` entered at the covered fact of its
owned locals `ownedAt j` with room `roomAt j`: a `CoveredJoinsReadyWith` body (`covered`), a jump to
a join point of `env` with variable arguments that hands it the owned locals (`jump`), a join
declaration whose variable `env` does not bind, whose body is ready at the covered fact of its owned
locals and its room, and whose continuation, which emits a join point, is ready with the join point
added to `env` (`joinPoint`), and a reset block with two join points (`resetArms`, as in
`CoveredJoinsReadyWith.resetArms`) whose reuse tail and delete body are ready with jumps to the join
points of `env`, when `env` binds none of the four join points of the block, and a field read
(`projection`), a nonpersistent `inc` (`increment`) or single `dec` (`decrement`), a `cases` on a
byte emitted as an `if` (`scalarCases`), a scalar literal `let` (`scalarLiteral`) and a constructor
`let` followed by its stores and a code that emits no join point (`constructor`) before ready code,
each carrying `fact` to the fact of the rest. When `scalarReads = true`, a scalar field read
(`scalarProjection`) may also come before ready code, every constructor `let` is of a constructor
with no `size_t` field and fewer than eight scalar bytes, whose `let` keeps the scalar areas
related, and each reset block allocates only such constructors. A body ready at `fact` is also
ready at every stronger fact (`weaken`). -/
inductive CoveredJumpsReadyAt
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (directContext : Direct.Context)
    (returnType : Expr)
    (caller : Clight.Function)
    (signatures : Name → Option (CountedSignature certified program runtime))
    (frame : List CertiLean.Runtime.Value)
    (finalHeadroom : Nat)
    (resetCalls : Bool)
    (scalarReads : Bool)
    (ownedAt : FVarId → List FVarId)
    (roomAt : FVarId → Nat) :
    JoinEnv → Nat → (CertiLean.Runtime.State → Prop) → Code .impure → Prop where
  /-- A `CoveredJoinsReadyWith` body, which jumps to no join point of `env`. -/
  | covered {env : JoinEnv} {headroom : Nat} {fact : CertiLean.Runtime.State → Prop}
      {code : Code .impure}
      (ready :
        CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls headroom fact code) :
      CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt env
          headroom fact code
  /-- `jmp j ids` to a join point `j` of `env` (`declared`) with variable arguments (`shape`), when
  the owned locals of `j` are its owned parameters followed by the kept owned locals `outer`
  (`joinOwned`), the owned locals `owned` are a permutation of the owned arguments, `outer` and the
  dropped locals `dropped` (`reorder`), the parameters of `j` have distinct names (`distinct`) and
  none has the name of a local of `outer` (`fresh`), and the room of `j` fits (`roomFits`). -/
  | jump {env : JoinEnv} {headroom : Nat} {owned outer dropped ids : List FVarId}
      {fvarId : FVarId} {declaration : FunDecl .impure} (arguments : Array (Arg .impure))
      (declared : env fvarId = some declaration)
      (shape : arguments.toList = ids.map fun id => (.fvar id : Arg .impure))
      (joinOwned :
        ownedAt declaration.fvarId =
          CertiLean.Runtime.ownedArguments (declaration.params.toList.map (·.borrow))
              (declaration.params.toList.map (·.fvarId)) ++ outer)
      (reorder :
        owned.Perm
          (CertiLean.Runtime.ownedArguments (declaration.params.toList.map (·.borrow)) ids ++
            outer ++ dropped))
      (distinct : (declaration.params.toList.map (·.fvarId.name)).Nodup)
      (fresh :
        ∀ other ∈ outer, ∀ param ∈ declaration.params.toList, param.fvarId.name ≠ other.name)
      (roomFits : roomAt declaration.fvarId ≤ headroom) :
      CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt env
          headroom (CoveredFact frame owned) (.jmp fvarId arguments)
  /-- `jp j := body; next` when `env` does not bind `j` (`fresh`), `body` is ready at the covered
  fact of `ownedAt j` from the room `roomAt j` (`bodyBounded`, `bodyReady`), and `next` emits a
  join point (`nextJoins`) and is ready with `j` added to `env` (`nextReady`). -/
  | joinPoint {env : JoinEnv} {headroom : Nat} {fact : CertiLean.Runtime.State → Prop}
      {declaration : FunDecl .impure} {next : Code .impure}
      (fresh : env declaration.fvarId = none)
      (bodyBounded : 1 + roomAt declaration.fvarId < 2 ^ 31)
      (bodyReady :
        CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt env
          (roomAt declaration.fvarId)
          (CoveredFact frame (ownedAt declaration.fvarId)) declaration.value)
      (nextJoins : Direct.emitJoinPoints directContext next ≠ .ok [])
      (nextReady :
        CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt
          (env.insert declaration) headroom fact next) :
      CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt env
          headroom fact (.jp declaration next)
  /-- The reset block of `CoveredJoinsReadyWith.resetArms`, with its premises, whose reuse tail
  (`bodyReady`) and delete body (`deleteReady`) are ready with jumps to the join points of `env`,
  when `env` binds none of the block, `keep`, `delete` and the reuse join point
  (`declFresh`, `keepFresh`, `deleteFresh`, `reuseFresh`), and, when `scalarReads = true`, every
  constructor `let` of `keep` and the reuse constructor have no `size_t` field and fewer than eight
  scalar bytes (`smallLets`, `reuseSmall`). -/
  | resetArms {env : JoinEnv} {headroom cost : Nat} {fact : CertiLean.Runtime.State → Prop}
      {fuel : Nat}
      {decl : FunDecl .impure} {next : Code .impure} {sw : Source.Ownership.ResetSwitch}
      {token flag : Param .impure} {owned : List FVarId} {indices : List Nat}
      {reuseJoin keepJoin deleteJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
      {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
      {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
      {lets : List (LetDecl .impure)} {code arms : Code .impure}
      {masked' owned' held : List FVarId} {indices' : List Nat} {reuseTail : Code .impure}
      (allowed : resetCalls = true)
      (smallLets : scalarReads = true → smallConstructorLets keepJoin.value = true)
      (reuseSmall : scalarReads = true → rsw.info.usize = 0 ∧ rsw.info.ssize < 8)
      (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
      (value : decl.value = .jp keepJoin (.jp deleteJoin arms))
      (keepValue :
        keepJoin.value = lets.foldr (fun declaration code => .let declaration code) code)
      (keepParams : keepJoin.params.toList = [])
      (deleteParams : deleteJoin.params.toList = [])
      (joinsDistinct : keepJoin.fvarId ≠ deleteJoin.fvarId)
      (armsReady :
        ResetArmsReady directContext token.fvarId keepJoin.fvarId deleteJoin.fvarId arms)
      (deleteHeader :
        Nonempty
          (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
      (chain :
        ResetLets directContext token.fvarId flag.fvarId lets sw.masked indices owned masked'
          indices' owned')
      (literals : ResetLiterals primitives runtimeHeader lets)
      (steps :
        ResetHeldReady certified program runtime primitives directContext caller signatures
          token.fvarId flag.fvarId masked'
          (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))
          (lets.map (·.fvarId)) (masked' ++ owned') code held cost)
      (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (params : decl.params.toList = [token, flag])
      (typed : Source.Ownership.resetArmsTyped next = true)
      (declarationType :
        ∀ {declaration : LetDecl .impure} {rest : Code .impure},
          next = .let declaration rest → declaration.type = ImpureType.uint8)
      (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
      (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
        ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
      (checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name)
      (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
      (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
      (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
      (distinct : token.fvarId.name ≠ flag.fvarId.name)
      (reuseSwitch :
        Source.Ownership.reuseSwitchOf? reuseFuel token.fvarId alternatives = some rsw)
      (reuseTarget : rsw.target = reuseJoin.fvarId)
      (reuseParams : reuseJoin.params.toList = [z])
      (flagType : directContext.localType flag.fvarId = some ImpureType.uint8)
      (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
      (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
      (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
      (consumedTypes :
        ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
          Direct.isObjectType type = true)
      (slowReorder : held.Perm (consumed ++ restOwned))
      (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
      (keptPairs : ∀ pair ∈ pairs, pair ∈ masked'.zip indices')
      (storedPositions :
        (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
      (fastReorder :
        (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm held)
      (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
      (entry :
        ∀ state, fact state → CoveredFact frame (sw.origin :: owned) state ∧
          ResetPositions sw.origin sw.released sw.masked indices state ∧
          ObjectLocalsBoxed directContext (sw.masked ++ owned) state)
      (stores : ScalarSetChain z.fvarId reuseTail reuseJoin.value)
      (storesJoins :
        reuseTail = reuseJoin.value ∨ Direct.emitJoinPoints directContext reuseJoin.value = .ok [])
      (declFresh : env decl.fvarId = none)
      (keepFresh : env keepJoin.fvarId = none)
      (deleteFresh : env deleteJoin.fvarId = none)
      (reuseFresh : env reuseJoin.fvarId = none)
      (bodyReady :
        CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt env
          headroom (CoveredFact frame (z.fvarId :: restOwned)) reuseTail)
      (deleteReady :
        CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt env
          (headroom + cost)
          (CoveredFact frame (sw.masked ++ owned)) deleteJoin.value) :
      CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt env
          (headroom + cost + sw.masked.length) fact (.jp decl next)
  /-- `let y := x.i` (`oproj`) of object type before a body ready at `nextFact`, when the
  projection and the write of `y` give `nextFact` from `fact` (`factWrite`). -/
  | projection {env : JoinEnv} {headroom : Nat} {fact nextFact : Runtime.State → Prop}
      {declaration : LetDecl .impure} {next : Code .impure} {index : Nat} {objectId : FVarId}
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (factWrite :
        ∀ {source : Runtime.State} {object result : Runtime.Value},
          fact source → source.read objectId = some object →
            CertiLean.Runtime.ObjectProjection index object source source result →
            nextFact (source.write declaration.fvarId result))
      (nextReady :
        CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt env
            headroom nextFact next) :
      CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt env
          headroom fact (.let declaration next)
  /-- A nonpersistent `inc x n c false` with `n ≤ LEAN_RC_INC_MAX` (`small`) before a body ready
  at `nextFact`, when every increment of the value of `x` from a state of `fact` with room for `n`
  reaches a state of `nextFact` (`transport`): `n` of the headroom is taken. -/
  | increment {env : JoinEnv} {headroom count : Nat} {fact nextFact : Runtime.State → Prop}
      {objectId : FVarId} {check : Bool} {next : Code .impure}
      (small : count ≤ 0x10000)
      (transport :
        ∀ {source later : Runtime.State} {value : Runtime.Value},
          fact source → source.read objectId = some value →
            CertiLean.Runtime.Increment value count check false source later →
              CountsFit count source → nextFact later)
      (nextReady :
        CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt env
            headroom nextFact next) :
      CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt env
          (headroom + count) fact (.inc objectId count check false next)
  /-- A nonpersistent single `dec x 1 check false none` before a body ready at `nextFact`, when
  every state of `fact` is `DecrementReady` at `x` with the held-out cells `cells` (`live`) and
  every decrement of the value of `x` from a state of `fact` reaches a state of `nextFact`
  (`transport`). -/
  | decrement {env : JoinEnv} {headroom : Nat} {fact nextFact : Runtime.State → Prop}
      {objectId : FVarId} {check : Bool} {next : Code .impure}
      {cells : List CertiLean.Runtime.Address}
      (live :
        ∀ {source : Runtime.State}, fact source → DecrementReady objectId source (cells := cells))
      (transport :
        ∀ {source later : Runtime.State} {value : Runtime.Value},
          fact source → source.read objectId = some value →
            CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
              nextFact later)
      (nextReady :
        CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt env
            headroom nextFact next) :
      CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt env
          headroom fact (.dec objectId 1 check false none next)
  /-- `cases x` on a byte local `x` emitted as an `if` (`route`), whose arms are ready at the same
  headroom and fact. -/
  | scalarCases {env : JoinEnv} {headroom : Nat} {fact : Runtime.State → Prop} {typeName : Name}
      {resultType : Expr} {discriminant : FVarId} {alternatives : List (Alt .impure)}
      (discriminantType : directContext.localType discriminant = some ImpureType.uint8)
      (route : caseAlternativesUseSwitch alternatives = false)
      (armsReady :
        ∀ alternative ∈ alternatives,
          CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
            returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt
              env headroom fact alternative.getCode) :
      CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt env
          headroom fact (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  /-- `let x := l` of an unboxed scalar literal `l`, when the literal step of the primitives is
  the concrete relation (`literalRefinement`), before a body ready at `nextFact`, when every
  evaluation of the `let` from a state of `fact`, followed by the write of `x`, reaches a state of
  `nextFact` (`transport`). -/
  | scalarLiteral {env : JoinEnv} {headroom : Nat} {fact nextFact : Runtime.State → Prop}
      {declaration : LetDecl .impure} {next : Code .impure} {literal : LitValue}
      (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit literal)
      (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
      (transport :
        ∀ {state evaluatedState : Runtime.State} {value : Runtime.Value},
          fact state →
            EvalLet (Runtime.model primitives) state declaration.type declaration.value
                evaluatedState value →
              nextFact ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
      (nextReady :
        CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt env
            headroom nextFact next) :
      CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt env
          headroom fact (.let declaration next)
  /-- `let x := ctor info arguments` of a constructor with a field (`reference`), followed by its
  front chain of scalar and `size_t` stores into `x` and a code that emits no join point
  (`nextJoins`), when the constructor step takes `fact` at a typed state to `nextFact`
  (`transport`), the stores keep `nextFact` (`scalarFact`, `usizeFact`), and the code after the
  stores (`ScalarSetChain.strip x next`) is ready at `nextFact`, and, when `scalarReads = true`,
  the constructor has no `size_t` field and fewer than eight scalar bytes (`small`). -/
  | constructor {env : JoinEnv} {headroom : Nat} {fact nextFact : Runtime.State → Prop}
      {declaration : LetDecl .impure} {next : Code .impure} {info : CtorInfo}
      {arguments : Array (Arg .impure)}
      (valueShape : declaration.value = .ctor info arguments)
      (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
      (small : scalarReads = true → info.usize = 0 ∧ info.ssize < 8)
      (transport :
        ∀ {state evaluatedState : Runtime.State} {value : Runtime.Value},
          fact state → SourceStateTyped directContext state →
            EvalLet (Runtime.model primitives) state declaration.type declaration.value
                evaluatedState value →
              nextFact ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
      (scalarFact :
        ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value}
          {wordIndex offset : Nat} {type : Expr},
          nextFact source →
            CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
                sourceValue type source later →
              nextFact later)
      (usizeFact :
        ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value} {index : Nat},
          nextFact source →
            CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
              nextFact later)
      (nextJoins : Direct.emitJoinPoints directContext next = .ok [])
      (nextReady :
        CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt env
            headroom nextFact (ScalarSetChain.strip declaration.fvarId next)) :
      CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt env
          headroom fact (.let declaration next)
  /-- When `scalarReads = true` (`reads`), `let y := sproj[n, k] x` at the scalar field type
  `fieldType` (`typed`), with `k` a multiple of the field's width (`aligned`) and
  `8 * n + k < 2 ^ 32` (`fit`), before a body ready at `nextFact`, when every evaluation of the
  `let` from a state of `fact`, followed by the write of `y`, reaches a state of `nextFact`
  (`transport`). -/
  | scalarProjection {env : JoinEnv} {headroom : Nat} {fact nextFact : Runtime.State → Prop}
      {declaration : LetDecl .impure} {next : Code .impure} {wordIndex offset : Nat}
      {objectId : FVarId} {fieldType : Correspondence.ScalarFieldType}
      (reads : scalarReads = true)
      (valueShape : declaration.value = .sproj wordIndex offset objectId)
      (typed : fieldType.supported.expr = declaration.type)
      (aligned : offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) = 0)
      (fit : 8 * wordIndex + offset < UInt32.size)
      (transport :
        ∀ {source : Runtime.State} {value : Runtime.Value},
          fact source →
            EvalLet (Runtime.model primitives) source declaration.type declaration.value source
                value →
              nextFact (source.write declaration.fvarId value))
      (nextReady :
        CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt
            env headroom nextFact next) :
      CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt
          env headroom fact (.let declaration next)
  /-- A body ready at `fact` is ready at every fact `stronger` that gives `fact` (`implies`). -/
  | weaken {env : JoinEnv} {headroom : Nat} {fact stronger : Runtime.State → Prop}
      {code : Code .impure}
      (ready :
        CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt
            env headroom fact code)
      (implies : ∀ state, stronger state → fact state) :
      CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls scalarReads ownedAt roomAt
          env headroom stronger code

/-- `CoveredJumpsReady`: `CoveredJumpsReadyAt` with no scalar field read (`scalarReads = false`). -/
abbrev CoveredJumpsReady
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (directContext : Direct.Context)
    (returnType : Expr)
    (caller : Clight.Function)
    (signatures : Name → Option (CountedSignature certified program runtime))
    (frame : List CertiLean.Runtime.Value)
    (finalHeadroom : Nat)
    (resetCalls : Bool)
    (ownedAt : FVarId → List FVarId)
    (roomAt : FVarId → Nat) :
    JoinEnv → Nat → (CertiLean.Runtime.State → Prop) → Code .impure → Prop :=
  CoveredJumpsReadyAt certified program runtime projectionIds primitives directContext returnType
    caller signatures frame finalHeadroom resetCalls false ownedAt roomAt

/-- `CoveredJumpsKeeps … root signatures scalarReads extra`: the laws by which a further entry
premise `extra` survives the steps of a `CoveredJumpsReadyAt` body at `scalarReads` outside its
covered bodies, the binder premises of
`JumpStructuralEnvironment.countedCoveredResetArmsRecursiveWith` with those of the field read,
`inc`, `dec`, scalar literal and constructor steps (which are among them). It holds at the trivial
premise (`CoveredJumpsKeeps.trivial`), and at `ScalarHeapReady` with `scalarReads = true` when no
name has a signature (`CoveredJumpsKeeps.scalarHeap`). -/
structure CoveredJumpsKeeps (program : CheckedProgram) (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives) (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context) (lowered : ToClight.LoweredFunction)
    (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (root : Option LexicalRoot)
    (signatures : Name → Option (CountedSignature certified program runtime))
    (scalarReads : Bool)
    (extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop where
  /-- `extra` survives the write of a local with the assignment of a local block. -/
  letAssign : KeepsLetAssign extra
  /-- `extra` survives a jump. -/
  jump : KeepsJump extra
  /-- `extra` survives a source increment with its count write. -/
  increment : KeepsIncrementZero extra
  /-- `extra` survives a count write of a decrement. -/
  decrement : KeepsDecrement extra
  /-- `extra` survives a release. -/
  release : KeepsRelease extra
  /-- `extra` survives a target step that preserves the existing blocks. -/
  preserve : KeepsPreserveTarget extra
  /-- `extra` survives an erase. -/
  erase : KeepsErase extra
  /-- `extra` survives a free. -/
  free : KeepsFree extra
  /-- `extra` survives a scalar store in an extended allocation. -/
  store : KeepsScalarStoreExtend extra
  /-- `extra` holds everywhere when some name has a signature (a covered call). -/
  calls : ∀ name, signatures name ≠ none → ∀ allocation state memory,
    extra allocation state memory
  /-- `extra` survives the allocation of a constructor object and the write of its local, given
  that the step keeps the scalar heap relation when the constructor has no machine-word field and
  under 8 scalar bytes, for such a constructor when `scalarReads = true`. -/
  constructor :
    ∀ {info : CtorInfo} {localId : FVarId} {allocation laterAllocation : BlockAllocation}
      {targetMemory laterMemory : Memory.State}
      {sourceState evaluatedState : CertiLean.Runtime.State}
      {values : List CertiLean.Runtime.Value} {value : CertiLean.Runtime.Value},
      (scalarReads = true → info.usize = 0 ∧ info.ssize < 8) →
      sourceState.allocateConstructor info values = (evaluatedState, value) →
        allocation.Extends laterAllocation →
        (∀ address found, sourceState.heap address = some found →
          address < allocation.sourceNext ∧
            targetMemory.PreservesReservedBlocks
              (fun block => block = allocation.embedding address) laterMemory) →
        (∃ reserved, AllocationStateRelation projectionIds reserved allocation
          sourceState targetMemory) →
        (info.usize = 0 → info.ssize < 8 →
          EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
              targetMemory →
            EmbeddedConstructorScalarHeapRelation laterAllocation.embedding
              ((Runtime.model primitives).write evaluatedState localId value).heap
              laterMemory) →
        extra allocation sourceState targetMemory →
          extra laterAllocation
            ((Runtime.model primitives).write evaluatedState localId value) laterMemory
  /-- `extra` survives a tagged box `let`, which keeps the source state. -/
  box :
    ∀ {joins : JoinEnv} {tail : List Clight.Statement}
      {scalarBoxHeader :
        ∀ type : Correspondence.ScalarBoxingType,
          Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
            LP64ClightContext.context runtimeHeader type}
      {declaration : LetDecl .impure} {next : Code .impure} {valueId : FVarId}
      {type : Correspondence.ScalarBoxingType} {loweringState : ToClight.State}
      {entryContinuation continuation :
        ClightSemantics.Continuation
          (clightModel program (ScalarBoxingRuntimeLayer.extend runtime))}
      {locals :
        ClightSemantics.LocalEnvironment
          (clightModel program (ScalarBoxingRuntimeLayer.extend runtime))}
      {targetTemps :
        ClightSemantics.TempEnvironment
          (clightModel program (ScalarBoxingRuntimeLayer.extend runtime))}
      {allocation : BlockAllocation} {targetMemory : Memory.State}
      {sourceState evaluatedState : CertiLean.Runtime.State}
      {destination : LetLocal directContext LP64ClightContext.context loweringState declaration}
      {fresh :
        ToClight.FreshTemporaryCertificate LP64ClightContext.context loweringState
          (ScalarBoxing.boxClightResult LP64ClightContext.context type)}
      {sourceInput value : CertiLean.Runtime.Value}
      {read :
        AllocationCapturedLocalRead program (ScalarBoxingRuntimeLayer.extend runtime)
          directContext loweringState locals targetTemps allocation targetMemory valueId
          sourceInput},
      LocatedEntryRelation program (ScalarBoxingRuntimeLayer.extend runtime)
          projectionIds directContext lowered.function lowered.stringTable
          entryContinuation loweringState locals targetTemps allocation targetMemory joins
          sourceState (.let declaration next) tail root →
        ∀ execution :
          ScalarBoxingExecution runtime program primitives type (scalarBoxHeader type)
            projectionIds lowered.function continuation locals targetTemps allocation
            sourceState evaluatedState targetMemory destination fresh valueId sourceInput value
            read,
          evaluatedState = sourceState →
          extra allocation sourceState targetMemory →
            extra execution.targetExecution.runtimeOutcome.laterAllocation
              (evaluatedState.write declaration.fvarId value)
              execution.targetExecution.finalMemory
  /-- `extra` survives a tag set of the reuse block. -/
  setTag :
    ∀ {tag : Nat} ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
      ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄,
      extra allocation source memory →
        GeneratedFunctionStateRelation projectionIds program.composites targetLocals
          allocation source memory →
        CertiLean.Runtime.SetTag (.heap address) tag source later →
        runtime.externalCall (ScalarSetRuntimeLayer.setTagExternal LP64ClightContext.context)
            [.pointer (allocation.embedding address) Offset.zero, .int (UInt32.ofNat tag)]
            memory runtime.emptyTrace .undefined laterMemory →
        memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
            laterMemory →
        Memory.assign program.composites ProjectionHeaderClight.signedIntType memory
            (allocation.embedding address) Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
            (.int (UInt32.ofNat tag)) laterMemory →
        extra allocation later laterMemory
  /-- `extra` survives an object field set of the reuse block. -/
  objectSet :
    ∀ {index : Nat} ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
      ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄ ⦃value : SourceValue⦄
      ⦃targetValue : Value⦄,
      extra allocation source memory →
        GeneratedFunctionStateRelation projectionIds program.composites targetLocals
          allocation source memory →
        CertiLean.Runtime.ObjectSet (.heap address) index value source later →
        EmbeddedValueRelation allocation.embedding value targetValue →
        runtime.externalCall (Clight1.ObjectSet.setterExternal LP64ClightContext.context)
            [.pointer (allocation.embedding address) Offset.zero, constructorNaturalValue index,
              targetValue]
            memory runtime.emptyTrace .undefined laterMemory →
        memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
            laterMemory →
        Memory.assign program.composites projectionIds.objectPointerType memory
            (allocation.embedding address) (Layout.constructorObjectFieldOffset index) .full
            targetValue laterMemory →
        extra allocation later laterMemory

/-- The laws of `CoveredJumpsKeeps` hold at the trivial further entry premise. -/
theorem CoveredJumpsKeeps.trivial {lowered : ToClight.LoweredFunction}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {root : Option LexicalRoot}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {scalarReads : Bool} :
    CoveredJumpsKeeps program runtime primitives projectionIds directContext lowered targetLocals
      root signatures scalarReads (fun _ _ _ => True) :=
  { letAssign := by unfold KeepsLetAssign; intros; exact True.intro
    jump := by unfold KeepsJump; intros; exact True.intro
    increment := by unfold KeepsIncrementZero; intros; exact True.intro
    decrement := by unfold KeepsDecrement; intros; exact True.intro
    release := by unfold KeepsRelease; intros; exact True.intro
    preserve := by unfold KeepsPreserveTarget; intros; exact True.intro
    erase := by unfold KeepsErase; intros; exact True.intro
    free := by unfold KeepsFree; intros; exact True.intro
    store := by unfold KeepsScalarStoreExtend; intros; exact True.intro
    calls := fun _ _ _ _ _ => True.intro
    constructor := fun _ _ _ _ _ _ _ => True.intro
    box := fun _ _ _ _ => True.intro
    setTag := by intros; exact True.intro
    objectSet := by intros; exact True.intro }

/-- The laws of `CoveredJumpsKeeps` hold at the scalar heap relation `ScalarHeapReady` with scalar
field reads (`scalarReads = true`) when no name has a signature (`noCalls`): the laws of
`ScalarHeapReady` for the `let`, jump, count, release, erase, free and target-only steps
(`ScalarHeapReady.keepsLetAssign`, `keepsJump`, `keepsIncrementZero`, `keepsDecrement`,
`keepsRelease`, `keepsPreserveTarget`, `keepsErase`, `keepsFree`), the scalar heap relation of the
step itself for a store and for a constructor with no `size_t` field and fewer than eight scalar
bytes, `EmbeddedConstructorScalarHeapRelation.callAssignLocal` for a tagged box, which keeps the
source heap, and `EmbeddedConstructorScalarHeapRelation.setTag` and `objectSet` for the sets of a
reuse block. -/
theorem CoveredJumpsKeeps.scalarHeap {lowered : ToClight.LoweredFunction}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {root : Option LexicalRoot}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (noCalls : ∀ name, signatures name = none) :
    CoveredJumpsKeeps program runtime primitives projectionIds directContext lowered targetLocals
      root signatures true ScalarHeapReady :=
  { letAssign := ScalarHeapReady.keepsLetAssign
    jump := ScalarHeapReady.keepsJump
    increment := ScalarHeapReady.keepsIncrementZero
    decrement := ScalarHeapReady.keepsDecrement
    release := ScalarHeapReady.keepsRelease
    preserve := ScalarHeapReady.keepsPreserveTarget
    erase := ScalarHeapReady.keepsErase
    free := ScalarHeapReady.keepsFree
    store := fun scalarHeap _ holds => scalarHeap holds
    calls := fun name signed => absurd (noCalls name) signed
    constructor := fun small _ _ _ _ scalar holds => scalar (small rfl).1 (small rfl).2 holds
    box := fun located execution same scalarHeap => by
      subst same
      change EmbeddedConstructorScalarHeapRelation _ _ _ at scalarHeap ⊢
      rw [CertiLean.Runtime.State.write_heap]
      exact EmbeddedConstructorScalarHeapRelation.callAssignLocal scalarHeap
        located.entry.invariant.state.runtime
        execution.targetExecution.runtimeOutcome.allocationExtension
        execution.targetExecution.runtimeOutcome.preservation
        ⟨_, _, execution.targetExecution.destinationLookup⟩ execution.targetExecution.assignment
    setTag := by
      intro _ _ _ _ _ _ _ holds relation set _ _ assign
      exact EmbeddedConstructorScalarHeapRelation.setTag relation.runtime holds set assign
    objectSet := by
      intro _ _ _ _ _ _ _ _ _ holds relation set _ _ _ assign
      exact EmbeddedConstructorScalarHeapRelation.objectSet relation.runtime holds set assign }

section Jumps

variable
    {ids : DataRuntimeHeaderClight.Identifiers} {functionDeclaration : Decl .impure}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {returnType : Expr} {finalHeadroom headroom : Nat} {frame : List CertiLean.Runtime.Value}
    {fact : CertiLean.Runtime.State → Prop} {code : Code .impure}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (constructorIncludes :
      ConstructorRuntimeLayer.Includes runtime program ids.release.projection)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CoveredCallRuns program runtime ids.release.projection primitives signatures)
    {resetCalls : Bool}
    (laws :
      resetCalls = true →
        ResetCallLaws program runtime ids.release.projection primitives signatures)
    (layer : ObjectTagLayer program runtime)
    (objectTagAbsent : targetLocals layer.ids.objectTag = none)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat} {env : JoinEnv}
    (ready :
      CoveredJumpsReady certified program runtime ids.release.projection primitives
        directContext returnType lowered.function signatures frame finalHeadroom resetCalls ownedAt
        roomAt env headroom fact code)
    (bounded : 1 + headroom < 2 ^ 31)
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}

include projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
  directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader functionNames
  compatibility argumentsEnvironment header constructorIncludes setterIncludes objectSetHeader
  tagHeader setters littleEndian runs laws layer objectTagAbsent structural ready bounded

omit ready in
/-- **Soundness of `CoveredJumpsReadyAt` under a further entry premise, for all programs.** The
counted simulation of `CoveredJumpsReady.countedReturnRecursive` for a body ready at `scalarReads`,
with the further entry premise `extra` at the entry of the body and of every join body (`bodies`),
when `extra` survives the steps outside the covered bodies (`keeps`) and, when
`scalarReads = true`, the program has the scalar getters of the header (`getters`) and `extra`
gives `ScalarHeapReady` (`scalarReady`): `CoveredJoinsReady.countedReturnRecursive` at each covered
body, whose entry premises are the first two of the three, `CountedJoinBodiesWith.coveredJump` at
each jump,
`CountedJoinBodiesWith.joinPoint` at each join declaration (with
`LocatedRecursiveWith.counted_iff_fits`),
`JumpStructuralEnvironment.countedCoveredResetArmsRecursiveWith` at each reset block with two join
points, and the With forms of the steps before a jump
(`LocatedEntryRelation.countedProjectionLetRecursiveWith`, `countedIncRecursiveWith`,
`countedDecCallRecursiveWith`, `LocatedRecursiveWith.scalarIfJoins`,
`countedScalarLiteralLetRecursiveWith`, `countedReferenceConstructorLetStripRecursiveStore` and
`countedScalarProjectionLetRecursiveWith`), and the simulation at the weaker fact under the stronger
one. -/
theorem CoveredJumpsReady.countedReturnRecursiveWith
    {scalarReads : Bool}
    (ready :
      CoveredJumpsReadyAt certified program runtime ids.release.projection primitives
        directContext returnType lowered.function signatures frame finalHeadroom resetCalls
        scalarReads ownedAt roomAt env headroom fact code)
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps :
      CoveredJumpsKeeps program runtime primitives ids.release.projection directContext lowered
        targetLocals root signatures scalarReads extra)
    (getters : scalarReads = true → GetterMembers program)
    (scalarReady :
      scalarReads = true →
        ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
          {memory : Memory.State},
          extra allocation state memory → ScalarHeapReady allocation state memory)
    (bodies :
      CountedJoinBodiesWith program runtime primitives ids.release.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType 0 finalHeadroom
        (fun declaration state =>
          CoveredFact frame (ownedAt declaration.fvarId) state ∧
            CountsFit (roomAt declaration.fvarId) state)
        extra sourceResult env root)
    {sourceJoins : JoinEnv} (sourceExtends : JoinEnv.Extends sourceJoins env)
    {clightTail : List Clight.Statement}
    (tailed : Direct.emitJoinPoints directContext code = .ok [] → clightTail = []) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      ids.release.projection directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime primitives ids.release.projection
          executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
      code clightTail root
      (entryPremises := [CountsReady headroom, fun _ state _ => fact state, extra]) := by
  have grows :
      ∀ {joins : JoinEnv} {env' : JoinEnv} {declaration : FunDecl .impure},
        JoinEnv.Extends joins env' → env' declaration.fvarId = none →
          JoinEnv.Extends (joins.insert declaration) env' :=
    fun grown fresh =>
      (grown.insert _).trans (JoinEnv.Extends.insert_of_fresh fresh)
  induction ready generalizing executionContinuation sourceJoins clightTail with
  | covered ready =>
      have recursive :=
        CoveredJoinsReady.countedReturnRecursive (rootAllocation := rootAllocation)
          (reserved := reserved) (rootMemory := rootMemory) (sourceResult := sourceResult)
          (executionContinuation := executionContinuation) (sourceJoins := sourceJoins)
          projection_eq certificate composites_eq includes
          decrementRefinement checkedProgramInput directTarget exclusive objectLayout namesNodup
          incrementHeader decrementHeader functionNames compatibility argumentsEnvironment header
          constructorIncludes setterIncludes objectSetHeader tagHeader setters littleEndian runs
          laws layer objectTagAbsent structural ready bounded tailed
      unfold CountedReturnRecursive CountedLocatedRecursiveWith at recursive
      intro valid avoids below unreserved _ _ _ _ _ located
      refine withEntryPremises_iff.mpr fun held =>
        withEntryPremises_iff.mp (recursive valid avoids below unreserved located)
          fun premise member => held premise ?_
      rcases List.mem_cons.mp member with rfl | member
      · exact List.mem_cons_self ..
      rcases List.mem_cons.mp member with rfl | member
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · cases member
  | jump arguments declared shape joinOwned reorder distinct fresh roomFits =>
      exact CountedJoinBodiesWith.coveredJump argumentsEnvironment header structural declared
        bodies sourceExtends shape joinOwned reorder distinct fresh roomFits keeps.jump
  | joinPoint fresh bodyBounded _ nextJoins _ bodyIh nextIh =>
      exact
        LocatedRecursiveWith.counted_iff_fits.mpr <|
          CountedJoinBodiesWith.joinPoint fresh bodies
            (fun bodyContinuation sameCall _ _ _ _ bodyLowering _ bodyExtends =>
              LocatedRecursiveWith.counted_iff_fits.mp <|
                bodyIh (bounded := bodyBounded)
                  (bodies := bodies.of_callContinuation_eq sameCall) (sourceExtends := bodyExtends)
                  (tailed := bodyLowering.lowering.clightJoins_eq_nil))
            (fun nextBodies _ nextExtends =>
              LocatedRecursiveWith.counted_iff_fits.mp <|
                nextIh (bounded := bounded) (bodies := nextBodies) (sourceExtends := nextExtends)
                  (tailed := fun joins => absurd joins nextJoins))
            sourceExtends
  | resetArms allowed smallLets reuseSmall switch value keepValue keepParams deleteParams
      joinsDistinct armsReady deleteHeader chain literals steps literalRefinement params typed
      declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh
      distinct reuseSwitch reuseTarget reuseParams flagType reference fits consumedArgs
      consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder zFresh entry stores
      storesJoins declFresh keepFresh deleteFresh reuseFresh _ _ bodyIh deleteIh =>
      have deleteExtends := grows (grows (grows sourceExtends declFresh) keepFresh) deleteFresh
      exact JumpStructuralEnvironment.countedCoveredResetArmsRecursiveWith projection_eq certificate
        composites_eq includes decrementRefinement checkedProgramInput directTarget exclusive
        objectLayout namesNodup incrementHeader decrementHeader functionNames compatibility
        argumentsEnvironment header constructorIncludes setterIncludes objectSetHeader tagHeader
        setters littleEndian (laws allowed) structural switch value keepValue keepParams
        deleteParams joinsDistinct armsReady deleteHeader chain literals steps literalRefinement
        params typed declarationType discriminantType releasedFresh checkReleased checkFresh
        tokenFresh flagFresh distinct reuseSwitch reuseTarget reuseParams flagType reference fits
        consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder
        zFresh (fun state holds => ⟨(entry state holds).1, fun _ _ => (entry state holds).2.1,
          (entry state holds).2.2⟩) stores storesJoins bounded keeps.letAssign keeps.jump
        keeps.increment
        keeps.decrement keeps.release keeps.preserve keeps.erase keeps.free
        keeps.store keeps.calls
        scalarReads
        (fun small allocated extension frames relation scalar holds =>
          keeps.constructor small allocated extension frames relation scalar holds)
        keeps.box
        (fun holds relation set call kept assign =>
          keeps.setTag holds relation set call kept assign)
        (fun holds relation set value call kept assign =>
          keeps.objectSet holds relation set value call kept assign)
        (fun {_} same {_} tailed => by
          have body :=
            bodyIh (bounded := by omega) (bodies := bodies.of_callContinuation_eq same)
              (sourceExtends := grows deleteExtends reuseFresh) (tailed := tailed)
          rw [same] at body
          exact body)
        (fun {_} same {_} tailed => by
          have body :=
            deleteIh (bounded := by omega) (bodies := bodies.of_callContinuation_eq same)
              (sourceExtends := deleteExtends) (tailed := tailed)
          rw [same] at body
          exact body)
        smallLets reuseSmall
  | projection valueShape objectType factWrite _ ih =>
      have next :=
        ih (bounded := bounded) (bodies := bodies) (sourceExtends := sourceExtends)
          (tailed := fun joins => tailed (by simpa only [Direct.emitJoinPoints] using joins))
      rw [projection_eq] at next ⊢
      exact LocatedEntryRelation.countedProjectionLetRecursiveWith certificate composites_eq
        functionNames compatibility valueShape objectType factWrite
        (fun _ outcome preservation held =>
          keeps.letAssign outcome.initialRelation.runtime outcome.finalRelation.runtime rfl
            outcome.allocationExtension preservation outcome.destinationLookup outcome.assignment
            held)
        next
  | increment small transport _ ih =>
      exact LocatedEntryRelation.countedIncRecursiveWith includes checkedProgramInput
        incrementHeader directTarget functionNames small transport keeps.increment
        (ih (bounded := by omega) (bodies := bodies) (sourceExtends := sourceExtends)
          (tailed := fun joins => tailed (by simpa only [Direct.emitJoinPoints] using joins)))
  | decrement live transport _ ih =>
      exact LocatedEntryRelation.countedDecCallRecursiveWith includes decrementRefinement
        checkedProgramInput decrementHeader functionNames live transport keeps.decrement
        keeps.release keeps.preserve nofun
        (ih (bounded := bounded) (bodies := bodies) (sourceExtends := sourceExtends)
          (tailed := fun joins => tailed (by simpa only [Direct.emitJoinPoints] using joins)))
  | scalarCases discriminantType route _ ih =>
      exact LocatedRecursiveWith.scalarIfJoins compatibility discriminantType route
        (by
          intro alternative member _ _ _ _ lowering
          have arm :=
            ih alternative member (bounded := bounded)
              (executionContinuation :=
                ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
              (bodies := bodies.of_callContinuation_eq
                (ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail
                  executionContinuation))
              (sourceExtends := sourceExtends) (clightTail := lowering.clightJoins)
              (tailed := lowering.clightJoins_eq_nil)
          rw [ClightSemantics.Continuation.callContinuation_afterSourceSeq] at arm
          exact arm)
  | scalarLiteral literalRefinement valueShape scalarLiteral transport _ ih =>
      exact LocatedEntryRelation.countedScalarLiteralLetRecursiveWith (certified := certified)
        ⟨argumentsEnvironment.directContext_eq⟩ literalRefinement valueShape scalarLiteral
        transport
        (fun located edge kept =>
          keeps.letAssign located.entry.invariant.state.runtime
            edge.child.entry.invariant.state.runtime (CertiLean.Runtime.State.write_heap _ _ _)
            (BlockAllocation.Extends.refl _) (Memory.State.PreservesExistingBlocks.refl _)
            edge.execution.targetExecution.destinationLookup
            edge.execution.targetExecution.assignment kept)
        (ih (bounded := bounded) (bodies := bodies) (sourceExtends := sourceExtends)
          (tailed := fun joins => tailed (by simpa only [Direct.emitJoinPoints] using joins)))
  | constructor valueShape reference small transport scalarFact usizeFact nextJoins _ ih =>
      obtain rfl := tailed (by simpa only [Direct.emitJoinPoints] using nextJoins)
      exact LocatedEntryRelation.countedReferenceConstructorLetStripRecursiveStore
        constructorIncludes setterIncludes argumentsEnvironment objectSetHeader setters
        littleEndian valueShape reference bounded transport
        (fun allocated extension frames relation scalar holds =>
          keeps.constructor small allocated extension frames relation scalar holds)
        keeps.store scalarFact usizeFact
        (ih (bounded := bounded) (bodies := bodies) (sourceExtends := sourceExtends)
          (tailed := fun _ => rfl))
  | scalarProjection reads valueShape typed aligned fit transport _ ih =>
      have next :=
        ih (bounded := bounded) (bodies := bodies) (sourceExtends := sourceExtends)
          (tailed := fun joins => tailed (by simpa only [Direct.emitJoinPoints] using joins))
      rw [projection_eq] at next ⊢
      exact LocatedEntryRelation.countedScalarProjectionLetRecursiveWith certificate composites_eq
        (getters reads) functionNames compatibility valueShape typed aligned fit littleEndian
        (scalarReady reads) keeps.letAssign transport next
  | weaken _ implies ih =>
      have recursive :=
        ih (bounded := bounded) (bodies := bodies) (sourceExtends := sourceExtends)
          (tailed := tailed)
      intro valid avoids below unreserved _ _ _ _ _ located
      refine withEntryPremises_iff.mpr fun held =>
        withEntryPremises_iff.mp (recursive valid avoids below unreserved located)
          fun premise member => ?_
      rcases List.mem_cons.mp member with rfl | member
      · exact held _ List.mem_cons_self
      rcases List.mem_cons.mp member with rfl | member
      · exact implies _ (held _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rcases List.mem_cons.mp member with rfl | member
      · exact held _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · cases member

/-- **Soundness of `CoveredJumpsReady`, for all programs.** Under the premises of
`CoveredJoinsReady.countedReturnRecursive` and join bodies of `env` simulated at headroom 0 and the
covered fact of the owned locals `ownedAt j` of each join point `j` with room `roomAt j`
(`bodies`), a `CoveredJumpsReady` body ready at `env` from `headroom` at `fact` has the counted
simulation from `headroom` to `finalHeadroom` (`CountedReturnRecursive`) at `fact`, under every
source join environment that extends `env`, before every Clight tail that is empty when the body
emits no join point. It is `CoveredJumpsReady.countedReturnRecursiveWith` at the trivial further
entry premise (`CoveredJumpsKeeps.trivial`, `CountedJoinBodies.withTrue_iff`,
`LocatedRecursiveWith.withTrue_iff`) with no scalar field read, whose covered bodies are
`CoveredJoinsReady.countedReturnRecursive`. -/
theorem CoveredJumpsReady.countedReturnRecursive
    (bodies :
      CountedJoinBodies program runtime primitives ids.release.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType 0 finalHeadroom
        (fun declaration state =>
          CoveredFact frame (ownedAt declaration.fvarId) state ∧
            CountsFit (roomAt declaration.fvarId) state)
        sourceResult env root)
    {sourceJoins : JoinEnv} (sourceExtends : JoinEnv.Extends sourceJoins env)
    {clightTail : List Clight.Statement}
    (tailed : Direct.emitJoinPoints directContext code = .ok [] → clightTail = []) :
    CountedReturnRecursive program runtime primitives ids.release.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom fact code root clightTail := by
  unfold CountedReturnRecursive CountedLocatedRecursiveWith
  exact LocatedRecursiveWith.withTrue_iff.mp <|
    CoveredJumpsReady.countedReturnRecursiveWith projection_eq certificate composites_eq includes
      decrementRefinement checkedProgramInput directTarget exclusive objectLayout namesNodup
      incrementHeader decrementHeader functionNames compatibility argumentsEnvironment header
      constructorIncludes setterIncludes objectSetHeader tagHeader setters littleEndian runs
      laws layer objectTagAbsent structural bounded ready CoveredJumpsKeeps.trivial nofun nofun
      (CountedJoinBodies.withTrue_iff.mp bodies) sourceExtends tailed

omit ready in
/-- **Soundness of `CoveredJumpsReadyAt` with scalar field reads, for all programs.** Under the
premises of `CoveredJumpsReady.countedReturnRecursive`, when no name has a signature (`noCalls`) and
the program has the scalar getters of the header (`getters`), a body ready with scalar field reads
(`scalarReads = true`, so each reset block allocates only constructors with no `size_t` field and
fewer than eight scalar bytes) from `headroom` at `fact` has the counted simulation under
the further entry premise `ScalarHeapReady` (the scalar areas of the constructor objects related),
when the join bodies of `env` are simulated under it (`bodies`). It is
`CoveredJumpsReady.countedReturnRecursiveWith` at `extra := ScalarHeapReady` with the laws
`CoveredJumpsKeeps.scalarHeap`. -/
theorem CoveredJumpsReadyAt.countedReturnRecursiveScalar
    (ready :
      CoveredJumpsReadyAt certified program runtime ids.release.projection primitives
        directContext returnType lowered.function signatures frame finalHeadroom resetCalls true
        ownedAt roomAt env headroom fact code)
    (noCalls : ∀ name, signatures name = none)
    (getters : GetterMembers program)
    (bodies :
      CountedJoinBodiesWith program runtime primitives ids.release.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType 0 finalHeadroom
        (fun declaration state =>
          CoveredFact frame (ownedAt declaration.fvarId) state ∧
            CountsFit (roomAt declaration.fvarId) state)
        ScalarHeapReady sourceResult env root)
    {sourceJoins : JoinEnv} (sourceExtends : JoinEnv.Extends sourceJoins env)
    {clightTail : List Clight.Statement}
    (tailed : Direct.emitJoinPoints directContext code = .ok [] → clightTail = []) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      ids.release.projection directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime primitives ids.release.projection
          executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
      code clightTail root
      (entryPremises := [CountsReady headroom, fun _ state _ => fact state, ScalarHeapReady]) :=
  CoveredJumpsReady.countedReturnRecursiveWith projection_eq certificate composites_eq includes
    decrementRefinement checkedProgramInput directTarget exclusive objectLayout namesNodup
    incrementHeader decrementHeader functionNames compatibility argumentsEnvironment header
    constructorIncludes setterIncludes objectSetHeader tagHeader setters littleEndian runs
    laws layer objectTagAbsent structural bounded ready (CoveredJumpsKeeps.scalarHeap noCalls)
    (fun _ => getters) (fun _ => id) bodies sourceExtends tailed

end Jumps

end CertiLean.CompCert.V318.Concrete.Runtime

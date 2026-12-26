/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.Covered.ResetArms

/-!
# Covered bodies whose object `cases` arms declare reset blocks

Lean's reset and reuse expansion puts the join declaration `jp resetjp t f := ...` of a reset
block inside the arm of the `cases` that matches the reset local, after the field reads of that
arm. The lowered arm is then followed by the join points it declares, so the counted simulation of
the arm is needed at a nonempty Clight tail, and the jumps of the block need the structural
environment of the function (`JumpStructuralEnvironment`) at the lexical root of its entries.

`CoveredJoinsReadyWith … returnType caller signatures frame finalHeadroom resetCalls headroom fact
code`: `code` is a tree of object `cases` emitted as an `if`
(`caseAlternativesUseSwitch alternatives = false`), or as a `switch` when `resetCalls = true`, on
locals that hold a constructor value in every source state of `fact` (each arm at `fact` of the
states in which it is selected, `AltSelected`), of field reads (`oproj`) that carry `fact` to the
fact of the rest, and of reset blocks with a reuse body (`countedCoveredResetReuseJoinRecursive`)
entered at their covered fact, whose reuse body is again ready at the headroom below the block,
ending in `CoveredCasesReady` bodies that emit no join point; when `resetCalls = true`, also of
reset blocks whose constructor and literal `let`s are followed by call `let`s
(`CoveredJoinsReadyWith.resetReuseCalls`). `CoveredJoinsReady` is `CoveredJoinsReadyWith` at
`resetCalls = true`.

* `CoveredJoinsReady.countedReturnRecursive`: the counted simulation from `headroom` to
  `finalHeadroom` (`CountedReturnRecursive`) at the fact `fact`, at the lexical root `root` of the
  structural environment `structural`, before every Clight tail that is empty when `code` emits no
  join point: `CoveredCasesReady.countedReturnRecursive` at each ready body,
  `countedObjectTagJoinsRecursive` at each `cases` (whose arms are followed by their own join
  points), `countedProjectionLetRecursive` at each field read, and
  `JumpStructuralEnvironment.countedCoveredResetReuseJoinRecursive` at each reset block, and
  `JumpStructuralEnvironment.countedCoveredResetCallsJoinRecursive` at each reset block whose
  constructor and literal `let`s are followed by call `let`s, given, when `resetCalls = true`, the
  image and frame laws of the calls over `CoveredCallRuns` calls (`ResetCallLaws`), and
  `JumpStructuralEnvironment.countedCoveredResetNestedJoinRecursive` at each reset block on a field
  local of an enclosing reset block, and `LocatedEntryRelation.countedResetArmsRecursiveWith` at the
  byte arms of a reset block body that declares two join points (`resetArms`).
* `ResetPositions.of_shape`: the field positions of a reset object of constructor shape before
  its field reads, from the layout of the constructor of its tag (`ResetPositions.of_layout`, in
  `CertiLean.Simulation.Concrete.Heap.Reset.Nested`).
* `ResetPositions.write_entry`: after `ResetPositions.write_projection` (in
  `CertiLean.Simulation.Concrete.Heap.Reset.Nested`), by which a field read of the reset object
  before the block moves its position to the masked locals, keeps the whole entry fact of the
  block (covered fact, positions, boxed object locals) across the read, and
  `CoveredJoinsReady.resetProjection` is the field read before a body ready at that fact.
* `ResetPositions.write_first`: the first field read of a reset object gives that entry fact
  when the layouts of its shape agree on their number of object fields, and
  `CoveredJoinsReady.firstResetProjection` is that read before a body ready at the entry fact.

It holds for every program, frame, headroom, fact and lexical root.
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

/-- A reset decision entered with the known and held locals of an interior program point. -/
abbrev CoveredResetDecisionFrom
    (certified : Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (context : Direct.Context) (returnType : Expr) (caller : Clight.Function)
    (signatures : Name → Option (CountedSignature certified program runtime))
    (frame : List CertiLean.Runtime.Value) (finalHeadroom : Nat)
    (sw : Source.Ownership.ResetSwitch) (token flag : FVarId) (indices : List Nat)
    (known held : List FVarId) (room : Nat) (code : Code .impure) : Prop :=
  let run := CoveredRunReady certified program runtime projectionIds primitives context returnType
    caller signatures frame finalHeadroom
  ResetDecisionReady certified program runtime primitives context caller signatures token flag
    sw.masked (fun held budget => HeldReuseLeaf context token flag sw.masked indices sw.size
      (fun param rest body => Direct.emitJoinPoints context body = .ok [] ∧
        run budget (param :: rest) (ScalarSetChain.strip param body)) held)
    (fun held budget body => Direct.emitJoinPoints context body = .ok [] ∧ run budget held body)
    known held room code

/-- A reset decision that finishes by returning from either a reuse join or deletion. Each leaf
enters the covered return checker at its own budget and its own remaining owned locals. -/
abbrev CoveredResetDecision
    (certified : Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (context : Direct.Context) (returnType : Expr) (caller : Clight.Function)
    (signatures : Name → Option (CountedSignature certified program runtime))
    (frame : List CertiLean.Runtime.Value) (finalHeadroom : Nat)
    (sw : Source.Ownership.ResetSwitch) (token flag : FVarId) (indices : List Nat)
    (owned : List FVarId) (room : Nat) (code : Code .impure) : Prop :=
  CoveredResetDecisionFrom certified program runtime projectionIds primitives context returnType
    caller signatures frame finalHeadroom sw token flag indices [] (sw.masked ++ owned) room code

/-- `CoveredJoinsReadyWith … returnType caller signatures frame finalHeadroom resetCalls headroom
fact code`: `code` is ready from the headroom `headroom` at the source-state fact `fact`: a
`CoveredCasesReady` body that emits no join point entered from `fact`, an object `cases` emitted as
an `if` (or as a `switch` when `resetCalls = true`) whose arms are ready, a field read before a
ready body, or a reset block with a reuse body whose reuse body is ready below the block; when
`resetCalls = true`, also a reset block whose reuse switch follows call `let`s and boxed scalar
`let`s (`resetReuseCalls`), a nonpersistent `inc` or single `dec` before a ready body
(`increment`, `decrement`, `decrementKnown`), a reset block whose body reads a field of one of
its masked locals before the reset block of that local, whose reuse body is the enclosing reuse
switch (`resetNested`), a `cases` on a byte emitted as an `if` whose arms are ready
(`scalarCases`), a reset block whose body declares a join point with the body of a
`resetReuseHeld` block and one with a body ready at the owned locals of the block, then branches on
bytes to jumps to them, deleting the reset token before the second (`resetArms`), a reset whose
byte decisions lead directly to reuse or deletion (`resetDecision`), and a reset
block whose body is, after field reads, the reset block of one of its masked locals, whose inner
reuse body runs held steps before the enclosing reuse switch (`resetReuseNestedHeld`), and such a
block whose inner reset block is a chain of reset blocks nested at any depth
(`resetReuseNestedChain`). -/
inductive CoveredJoinsReadyWith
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
    (resetCalls : Bool) :
    Nat → (CertiLean.Runtime.State → Prop) → Code .impure → Prop where
  /-- A `CoveredCasesReady` body at `owned` and `extra` that emits no join point, entered from
  every source state of `fact` (`implies`). -/
  | cases {headroom : Nat} {fact : CertiLean.Runtime.State → Prop} {owned : List FVarId}
      {extra : CertiLean.Runtime.State → Prop} {code : Code .impure}
      (ready :
        CoveredCasesReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom owned extra code)
      (joinPoints : Direct.emitJoinPoints directContext code = .ok [])
      (implies :
        ∀ state, fact state → CoveredFact frame owned state ∧ extra state) :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom fact code
  /-- `cases x` on a local `x` of object type that holds a constructor value in every source state
  of `fact`, emitted as an `if`, or as a `switch` when `resetCalls = true` (`route`), whose
  alternatives are ready at the same headroom and at `fact` of the states in which the alternative
  is selected (`AltSelected`). -/
  | objectCases {headroom : Nat} {fact : CertiLean.Runtime.State → Prop} {typeName : Name}
      {resultType : Expr} {discriminant : FVarId} {alternatives : List (Alt .impure)}
      {discriminantType : Expr}
      (discriminantLookup : directContext.localType discriminant = some discriminantType)
      (objectType : Direct.isObjectType discriminantType = true)
      (discriminantShape :
        ∀ (sourceState : CertiLean.Runtime.State) (value : CertiLean.Runtime.Value),
          fact sourceState → sourceState.read discriminant = some value →
            ObjectTagDiscriminant sourceState value)
      (route : caseAlternativesUseSwitch alternatives = true → resetCalls = true)
      (armsReady :
        ∀ alternative ∈ alternatives,
          CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
            returnType caller signatures frame finalHeadroom resetCalls headroom
            (fun state => fact state ∧ AltSelected primitives discriminant alternative state)
            alternative.getCode) :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom fact
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  /-- `let y := x.i` (`oproj`) of object type before a body that is ready at `nextFact`, when the
  projection and the write of `y` give `nextFact` from `fact` (`factWrite`). -/
  | projection {headroom : Nat} {fact nextFact : CertiLean.Runtime.State → Prop}
      {declaration : LetDecl .impure} {next : Code .impure} {index : Nat} {objectId : FVarId}
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (factWrite :
        ∀ {source : CertiLean.Runtime.State} {object result : CertiLean.Runtime.Value},
          fact source → source.read objectId = some object →
            CertiLean.Runtime.ObjectProjection index object source source result →
            nextFact (source.write declaration.fvarId result))
      (nextReady :
        CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls headroom nextFact next) :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom fact
        (.let declaration next)
  /-- A reset block `jp resetjp t f := (lets; jp reusejp z := body; cases f ...); next`, whose
  constructor and literal `let`s `lets` meet `ResetLets` (`chain`) and the literal premises
  `ResetLiterals` (`literals`), with the premises
  of `JumpStructuralEnvironment.countedCoveredResetReuseJoinRecursive`, entered from every source
  state of `fact` at its covered fact (`entry`), whose reuse body is ready at the headroom
  `headroom` and the covered fact of `z` and the locals `restOwned` (`bodyReady`). -/
  | resetReuse {headroom : Nat} {fact : CertiLean.Runtime.State → Prop} {fuel : Nat}
      {decl : FunDecl .impure} {next : Code .impure} {sw : Source.Ownership.ResetSwitch}
      {token flag : Param .impure} {owned : List FVarId} {indices : List Nat}
      {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
      {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
      {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
      {lets : List (LetDecl .impure)} {masked' owned' : List FVarId} {indices' : List Nat}
      (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
      (value :
        decl.value = lets.foldr (fun declaration code => .let declaration code)
          (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩))))
      (chain :
        ResetLets directContext token.fvarId flag.fvarId lets sw.masked indices owned masked'
          indices' owned')
      (literals : ResetLiterals primitives runtimeHeader lets)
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
      (slowReorder : (masked' ++ owned').Perm (consumed ++ restOwned))
      (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
      (keptPairs : ∀ pair ∈ pairs, pair ∈ masked'.zip indices')
      (storedPositions :
        (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
      (fastReorder :
        (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm
          (masked' ++ owned'))
      (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
      (entry :
        ∀ state, fact state → CoveredFact frame (sw.origin :: owned) state ∧
          ResetPositions sw.origin sw.released sw.masked indices state ∧
          ObjectLocalsBoxed directContext (sw.masked ++ owned) state)
      (bodyReady :
        CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls headroom
          (CoveredFact frame (z.fvarId :: restOwned)) reuseJoin.value) :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls (headroom + sw.masked.length)
        fact (.jp decl next)
  /-- When `resetCalls = true` (`allowed`): a reset block
  `jp resetjp t f := (lets; callLets; jp reusejp z := body; cases f ...); next` as in `resetReuse`,
  whose call `let`s and boxed scalar `let`s `callLets`, in any order after the constructor and
  literal `let`s, go from the owned locals `masked' ++ owned'` to `held` at the summed callee cost
  `cost` (`calls`, with the literal premise of the boxed scalar `let`s, `bodyLiterals`) and bind no
  name of `t`, `f` or of a local of `masked'` (`namesFresh`), with the reuse switch on the owned
  locals `held` (`slowReorder`, `fastReorder`): the block is ready from
  `headroom + cost + sw.masked.length`. -/
  | resetReuseCalls {headroom cost : Nat} {fact : CertiLean.Runtime.State → Prop} {fuel : Nat}
      {decl : FunDecl .impure} {next : Code .impure} {sw : Source.Ownership.ResetSwitch}
      {token flag : Param .impure} {owned : List FVarId} {indices : List Nat}
      {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
      {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
      {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
      {lets callLets : List (LetDecl .impure)} {masked' owned' held : List FVarId}
      {indices' : List Nat}
      (allowed : resetCalls = true)
      (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
      (value :
        decl.value = lets.foldr (fun declaration code => .let declaration code)
          (callLets.foldr (fun declaration code => .let declaration code)
            (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))))
      (chain :
        ResetLets directContext token.fvarId flag.fvarId lets sw.masked indices owned masked'
          indices' owned')
      (literals : ResetLiterals primitives runtimeHeader lets)
      (calls :
        ResetBodyReady certified program runtime directContext caller signatures
          (masked' ++ owned') callLets held cost)
      (bodyLiterals :
        ∀ ⦃declaration : LetDecl .impure⦄, declaration ∈ callLets →
          ∀ ⦃index : Nat⦄, Clight1.BoxedScalarValue index declaration.value →
            CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (namesFresh :
        ∀ declaration ∈ callLets, token.fvarId.name ≠ declaration.fvarId.name ∧
          flag.fvarId.name ≠ declaration.fvarId.name ∧
          ∀ other ∈ masked', other.name ≠ declaration.fvarId.name)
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
      (bodyReady :
        CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls headroom
          (CoveredFact frame (z.fvarId :: restOwned)) reuseJoin.value) :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls
        (headroom + cost + sw.masked.length) fact (.jp decl next)
  /-- When `resetCalls = true` (`allowed`): a reset block
  `jp resetjp t f := (lets; steps; jp reusejp z := body; cases f ...); next` as in `resetReuse`
  (with the field positions of `entry` asked only at the states where `sw.origin` reads a heap
  cell), whose call `let`s, boxed scalar `let`s and releases `steps` after the constructor and literal
  `let`s go from the owned locals `masked' ++ owned'` to `held` at the summed callee cost `cost`,
  with the locals of `lets` counted at their start (`steps`, `ResetHeldReady`, with the literal
  premise `literalRefinement`), with the reuse switch
  on the owned locals `held` (`slowReorder`, `fastReorder`), and whose reuse body is a chain of
  stores into `z` (`stores`, `ScalarSetChain`) before a body `reuseTail` ready at the covered fact
  of `z` and `restOwned` (`bodyReady`), the chain empty or the reuse body emitting no join point
  (`storesJoins`): the block is ready from `headroom + cost + sw.masked.length`. -/
  | resetReuseHeld {headroom cost : Nat} {fact : CertiLean.Runtime.State → Prop} {fuel : Nat}
      {decl : FunDecl .impure} {next : Code .impure} {sw : Source.Ownership.ResetSwitch}
      {token flag : Param .impure} {owned : List FVarId} {indices : List Nat}
      {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
      {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
      {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
      {lets : List (LetDecl .impure)} {code : Code .impure} {masked' owned' held : List FVarId}
      {indices' : List Nat} {reuseTail : Code .impure}
      (allowed : resetCalls = true)
      (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
      (value : decl.value = lets.foldr (fun declaration code => .let declaration code) code)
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
          (∀ cell, state.read sw.origin = some (.heap cell) →
            ResetPositions sw.origin sw.released sw.masked indices state) ∧
          ObjectLocalsBoxed directContext (sw.masked ++ owned) state)
      (stores : ScalarSetChain z.fvarId reuseTail reuseJoin.value)
      (storesJoins :
        reuseTail = reuseJoin.value ∨ Direct.emitJoinPoints directContext reuseJoin.value = .ok [])
      (bodyReady :
        CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls headroom
          (CoveredFact frame (z.fvarId :: restOwned)) reuseTail) :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls
        (headroom + cost + sw.masked.length) fact (.jp decl next)
  /-- A reset whose body branches before choosing whether to reuse or delete this token. -/
  | resetDecision {room fuel : Nat} {fact : CertiLean.Runtime.State → Prop}
      {decl : FunDecl .impure} {next : Code .impure} {sw : Source.Ownership.ResetSwitch}
      {token flag : Param .impure} {indices : List Nat} {owned : List FVarId}
      (allowed : resetCalls = true)
      (deleteHeader : Nonempty (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader))
      (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
      (params : decl.params.toList = [token, flag])
      (typed : Source.Ownership.resetArmsTyped next = true)
      (declarationType : ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8)
      (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
      (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
        ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
      (checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name)
      (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
      (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
      (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
      (distinct : token.fvarId.name ≠ flag.fvarId.name)
      (entry : ∀ state, fact state → CoveredFact frame (sw.origin :: owned) state ∧
        (∀ cell, state.read sw.origin = some (.heap cell) →
          ResetPositions sw.origin sw.released sw.masked indices state) ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) state)
      (body : CoveredResetDecision certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom sw token.fvarId flag.fvarId indices
        owned room decl.value) :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls (room + sw.masked.length) fact
        (.jp decl next)
  /-- A nonpersistent `inc x n check false` with `n ≤ LEAN_RC_INC_MAX` (`small`) before a body
  that is ready at `nextFact`, when every increment by `n` of the value of `x` from a state of
  `fact` with `CountsFit n` reaches a state of `nextFact` (`transport`): ready from
  `headroom + n`, when `resetCalls = true`. -/
  | increment {headroom count : Nat} {fact nextFact : CertiLean.Runtime.State → Prop}
      {objectId : FVarId} {check : Bool} {next : Code .impure}
      (allowed : resetCalls = true)
      (small : count ≤ 0x10000)
      (transport :
        ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
          fact source → source.read objectId = some value →
            CertiLean.Runtime.Increment value count check false source later →
              CountsFit count source → nextFact later)
      (nextReady :
        CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls headroom nextFact next) :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls (headroom + count) fact
        (.inc objectId count check false next)
  /-- A nonpersistent single `dec x 1 check false none`, final or not, before a body that is ready
  at `nextFact`, when every state of `fact` is `DecrementReady` at `x` with the held-out cells
  `cells` (`live`) and every decrement of the value of `x` from a state of `fact` reaches a state
  of `nextFact` (`transport`): ready from `headroom`, when `resetCalls = true`. -/
  | decrement {headroom : Nat} {fact nextFact : CertiLean.Runtime.State → Prop}
      {objectId : FVarId} {check : Bool} {next : Code .impure}
      {cells : List CertiLean.Runtime.Address}
      (allowed : resetCalls = true)
      (live :
        ∀ {source : CertiLean.Runtime.State}, fact source →
          DecrementReady objectId source (cells := cells))
      (transport :
        ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
          fact source → source.read objectId = some value →
            CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
              nextFact later)
      (nextReady :
        CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls headroom nextFact next) :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom fact
        (.dec objectId 1 check false none next)
  /-- A nonpersistent single `dec x 1 check false (some n)` with a known object count
  `n < 2 ^ 32` (`fit`), final or not, before a body that is ready at `nextFact`, when at every
  state of `fact` where `x` names a heap object the worklist of the object is `ReleaseReady`
  (`live`) and every decrement of the value of `x` from a state of `fact` reaches a state of
  `nextFact` (`transport`): ready from `headroom`, when `resetCalls = true`. -/
  | decrementKnown {headroom : Nat} {fact nextFact : CertiLean.Runtime.State → Prop}
      {objectId : FVarId} {check : Bool} {objects : Nat} {next : Code .impure}
      (allowed : resetCalls = true)
      (fit : objects < 2 ^ 32)
      (live :
        ∀ {source : CertiLean.Runtime.State} {address : SourceAddress}, fact source →
          source.read objectId = some (.heap address) →
            CertiLean.Runtime.ReleaseReady source [.heap address] false)
      (transport :
        ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
          fact source → source.read objectId = some value →
            CertiLean.Runtime.ReferenceDecrement value 1 check false (some objects) source
              later →
              nextFact later)
      (nextReady :
        CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls headroom nextFact next) :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom fact
        (.dec objectId 1 check false (some objects) next)
  /-- When `resetCalls = true` (`allowed`): a reset block
  `jp resetjp t f := (let b := i.j; jp resetjp' t' f' := (jp reusejp' z' := (jp reusejp z := body;
  cases f ...); cases f' ...); next'); next` of the reset local `o`, whose body reads the field `b`
  of its masked local `i` (`value`, `readValue`) before the reset block of `i` (`innerSwitch`, with
  the one masked local `b`, `innerMasked`), whose reuse body is the reuse switch of the block of `o`
  on the owned locals that the inner one leaves (`innerReuseValue`), with the premises of
  `JumpStructuralEnvironment.countedCoveredResetNestedJoinRecursive`: entered at the covered fact of
  `o :: owned`, the positions of the block, no unboxed scalar in an object local of
  `masked ++ owned`, the constructor shapes `ResetFieldsShaped shapes` and no unboxed scalar in an
  object local of `boxedLocals` (`entry`), with `body` ready at the covered fact of
  `z :: restOwned` from `headroom`, the block is ready from
  `headroom + inner.masked.length + sw.masked.length`. -/
  | resetNested {headroom : Nat} {fact : CertiLean.Runtime.State → Prop}
      (allowed : resetCalls = true)
      {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
      {sw : Source.Ownership.ResetSwitch} {token flag : Param .impure}
      {owned : List FVarId} {indices : List Nat}
      (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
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
      {shapes : List (FVarId × List ConstructorLayout)} {boxedLocals : List FVarId}
      (guardedFresh : ∀ other ∈ shapes.map Prod.fst ++ boxedLocals, other.name ≠ sw.check.name ∧
        other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
        ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
      {read : LetDecl .impure} {index count : Nat} {layouts : List ConstructorLayout}
      {innerFuel : Nat} {innerDecl : FunDecl .impure} {innerNext : Code .impure}
      {inner : Source.Ownership.ResetSwitch} {innerToken innerFlag : Param .impure}
      {innerOwned : List FVarId}
      (value : decl.value = .let read (.jp innerDecl innerNext))
      (readValue : read.value = .oproj index inner.origin)
      (readType : Direct.isObjectType read.type = true)
      (member : (inner.origin, layouts) ∈ shapes)
      (sized : ∀ layout ∈ layouts, layout.objectFields = count)
      (positions : (index :: inner.released.map Prod.snd).Perm (List.range count))
      (reorder : (sw.masked ++ owned).Perm (inner.origin :: innerOwned))
      (sub : ∀ id ∈ innerOwned, id ∈ boxedLocals)
      (readFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ read.fvarId.name)
      (readTokenFresh : token.fvarId.name ≠ read.fvarId.name)
      (readFlagFresh : flag.fvarId.name ≠ read.fvarId.name)
      (innerSwitch : Source.Ownership.resetSwitchOf? innerFuel innerDecl innerNext = some inner)
      (innerMasked : inner.masked = [read.fvarId])
      (innerParams : innerDecl.params.toList = [innerToken, innerFlag])
      (innerTyped : Source.Ownership.resetArmsTyped innerNext = true)
      (innerDeclarationType :
        ∀ {declaration : LetDecl .impure} {rest : Code .impure},
          innerNext = .let declaration rest → declaration.type = ImpureType.uint8)
      (innerDiscriminantType : directContext.localType inner.check = some ImpureType.uint8)
      (innerReleasedFresh : ∀ pair ∈ inner.released, inner.origin.name ≠ pair.1.name ∧
        ∀ other ∈ inner.masked ++ inner.origin :: innerOwned, other.name ≠ pair.1.name)
      (innerCheckReleased : ∀ pair ∈ inner.released, pair.1.name ≠ inner.check.name)
      (innerCheckFresh : ∀ other ∈ inner.masked ++ innerOwned, other.name ≠ inner.check.name)
      (innerTokenFresh :
        ∀ other ∈ inner.masked ++ inner.origin :: innerOwned, other.name ≠ innerToken.fvarId.name)
      (innerFlagFresh :
        ∀ other ∈ inner.masked ++ inner.origin :: innerOwned, other.name ≠ innerFlag.fvarId.name)
      (innerDistinct : innerToken.fvarId.name ≠ innerFlag.fvarId.name)
      (outerFresh : ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
        other.name ≠ inner.check.name ∧ other.name ≠ innerToken.fvarId.name ∧
          other.name ≠ innerFlag.fvarId.name ∧ ∀ pair ∈ inner.released, other.name ≠ pair.1.name)
      {innerReuse : FunDecl .impure} {innerTypeName : Name} {innerResultType : Expr}
      {innerAlternatives : List (Alt .impure)} {innerRsw : Source.Ownership.ReuseSwitch}
      {innerReuseFuel : Nat} {innerZ : Param .impure} {innerConsumed innerRest : List FVarId}
      {innerPairs : List (FVarId × Nat)}
      (innerValue :
        innerDecl.value = .jp innerReuse
          (.cases (.mk innerTypeName innerResultType innerFlag.fvarId ⟨innerAlternatives⟩)))
      (innerReuseSwitch :
        Source.Ownership.reuseSwitchOf? innerReuseFuel innerToken.fvarId innerAlternatives =
          some innerRsw)
      (innerReuseTarget : innerRsw.target = innerReuse.fvarId)
      (innerReuseParams : innerReuse.params.toList = [innerZ])
      (innerFlagType : directContext.localType innerFlag.fvarId = some ImpureType.uint8)
      (innerReference :
        ¬(innerRsw.info.size = 0 && innerRsw.info.usize = 0 && innerRsw.info.ssize = 0))
      (innerFits : ∀ y ∈ innerRsw.scalars, ScalarSlotFits y.1)
      (innerConsumedArgs : innerRsw.args = innerConsumed.map fun id => (.fvar id : Arg .impure))
      (innerConsumedTypes :
        ∀ id ∈ innerConsumed, ∃ type, directContext.localType id = some type ∧
          Direct.isObjectType type = true)
      (innerSlowReorder : (inner.masked ++ innerOwned).Perm (innerConsumed ++ innerRest))
      (innerAllocFresh : ∀ other ∈ innerRest, other.name ≠ innerRsw.alloc.fvarId.name)
      (innerKeptPairs : ∀ pair ∈ innerPairs, pair ∈ inner.masked.zip [index])
      (innerStoredPositions :
        (innerRsw.stores.map Prod.fst ++ innerPairs.map Prod.snd).Perm (List.range inner.size))
      (innerFastReorder :
        (reuseStoredLocals innerRsw.stores ++ (innerPairs.map Prod.fst ++ innerRest)).Perm
          (inner.masked ++ innerOwned))
      (innerZFresh : ∀ other ∈ innerRest, other.name ≠ innerZ.fvarId.name)
      (innerReuseFresh : ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
        other.name ≠ innerRsw.alloc.fvarId.name ∧ other.name ≠ innerZ.fvarId.name)
      (innerOwnedAllocFresh : ∀ other ∈ innerOwned, other.name ≠ innerRsw.alloc.fvarId.name)
      (innerRestKept : ∀ id ∈ innerRest, id ∈ innerOwned)
      {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
      {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
      {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
      (innerReuseValue :
        innerReuse.value =
          .jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))
      (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel token.fvarId alternatives = some rsw)
      (reuseTarget : rsw.target = reuseJoin.fvarId)
      (reuseParams : reuseJoin.params.toList = [z])
      (flagType : directContext.localType flag.fvarId = some ImpureType.uint8)
      (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
      (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
      (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
      (consumedTypes :
        ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
          Direct.isObjectType type = true)
      (slowReorder : (innerZ.fvarId :: innerRest).Perm (consumed ++ restOwned))
      (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
      (keptPairs : ∀ pair ∈ pairs, pair ∈ sw.masked.zip indices)
      (storedPositions :
        (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
      (fastReorder :
        (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm
          (innerZ.fvarId :: innerRest))
      (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
      (entry :
        ∀ state, fact state → CoveredFact frame (sw.origin :: owned) state ∧
          ResetPositions sw.origin sw.released sw.masked indices state ∧
          ObjectLocalsBoxed directContext (sw.masked ++ owned) state ∧
          ResetFieldsShaped shapes state ∧ ObjectLocalsBoxed directContext boxedLocals state)
      (bodyReady :
        CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls headroom
          (CoveredFact frame (z.fvarId :: restOwned)) reuseJoin.value) :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls
        (headroom + inner.masked.length + sw.masked.length) fact (.jp decl next)
  /-- When `resetCalls = true`: `cases x` on a local `x` of type `UInt8`, emitted as an `if`
  (`route`), whose alternatives are ready at the same headroom and fact. -/
  | scalarCases {headroom : Nat} {fact : CertiLean.Runtime.State → Prop} {typeName : Name}
      {resultType : Expr} {discriminant : FVarId} {alternatives : List (Alt .impure)}
      (allowed : resetCalls = true)
      (discriminantType : directContext.localType discriminant = some ImpureType.uint8)
      (route : caseAlternativesUseSwitch alternatives = false)
      (armsReady :
        ∀ alternative ∈ alternatives,
          CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
            returnType caller signatures frame finalHeadroom resetCalls headroom fact
            alternative.getCode) :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom fact
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  /-- When `resetCalls = true` (`allowed`): a reset block `jp resetjp t f := (jp keep :=
  (lets; steps; jp reusejp z := body; cases f ...); jp delete := fresh; arms); next` whose body
  declares two join points without parameters, `keep` with the body of a `resetReuseHeld` block
  (`keepValue`) and `delete`, then branches on bytes to jumps to `keep` and to `del t` before
  jumps to `delete` (`armsReady`, `ResetArmsReady`), when the reconstructed header retains
  `lean_del_object` (`deleteHeader`) and the body `fresh` of `delete` is ready from
  `headroom + cost` at the owned locals `masked ++ owned` (`deleteReady`), with `entry` and the
  reuse body as in `resetReuseHeld` (`stores`, `storesJoins`, `bodyReady`): the block is ready from
  `headroom + cost + sw.masked.length`. -/
  | resetArms {headroom cost : Nat} {fact : CertiLean.Runtime.State → Prop} {fuel : Nat}
      {decl : FunDecl .impure} {next : Code .impure} {sw : Source.Ownership.ResetSwitch}
      {token flag : Param .impure} {owned : List FVarId} {indices : List Nat}
      {reuseJoin keepJoin deleteJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
      {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
      {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
      {lets : List (LetDecl .impure)} {code arms : Code .impure}
      {masked' owned' held : List FVarId} {indices' : List Nat} {reuseTail : Code .impure}
      (allowed : resetCalls = true)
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
          (∀ cell, state.read sw.origin = some (.heap cell) →
            ResetPositions sw.origin sw.released sw.masked indices state) ∧
          ObjectLocalsBoxed directContext (sw.masked ++ owned) state)
      (stores : ScalarSetChain z.fvarId reuseTail reuseJoin.value)
      (storesJoins :
        reuseTail = reuseJoin.value ∨ Direct.emitJoinPoints directContext reuseJoin.value = .ok [])
      (bodyReady :
        CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls headroom
          (CoveredFact frame (z.fvarId :: restOwned)) reuseTail)
      (deleteReady :
        CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls (headroom + cost)
          (CoveredFact frame (sw.masked ++ owned)) deleteJoin.value) :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls
        (headroom + cost + sw.masked.length) fact (.jp decl next)
  /-- When `resetCalls = true`: a reset block of `x` whose body, after the field reads `lets` of a
  masked local `h` of the block (`reads`), is the reset block of `h`, entered at the covered fact of
  `x :: owned`, the field positions of `x` and `HolderFields h count` (`entry`), with the premises
  of the two blocks as in `JumpStructuralEnvironment.countedCoveredResetHolderHeldJoinWith`, whose
  inner reuse body runs the steps of `ResetHeldReady` (call `let`s, boxed scalars, releases, `inc`s,
  field projections with their `inc`, scalar literals, scalar and machine-word sets, `Nat` literals
  of an object type) on the owned locals `z' :: restOwned'` of the inner reuse switch before the
  reuse switch of the outer block (`innerSteps`, with the literal premise `literalRefinement`,
  asked only when one of the two blocks runs a step before its reuse join point),
  which then runs on the owned locals `held` that the steps leave, and whose inner block runs,
  before its reuse join point, the steps of `ResetHeldReady` with no call (at no signature) on the
  owned locals `masked' ++ owned'` of the inner block (`innerPre`), whose inner reuse switch then
  runs on the owned locals `innerHeld` that they leave, as in
  `{ o with inner := { o.inner with n := o.inner.m }, k := 3 }`: ready from
  `headroom + cost + innerCost + masked'.length + masked.length`, `cost` and `innerCost` the costs
  of the steps, when `body` is ready from `headroom` at the covered fact of `z :: restOwned`. -/
  | resetReuseNestedHeld {headroom cost : Nat} {fact : CertiLean.Runtime.State → Prop}
      (allowed : resetCalls = true) {fuel : Nat}
      {decl : FunDecl .impure} {next : Code .impure} {sw : Source.Ownership.ResetSwitch}
      {token flag : Param .impure} {owned : List FVarId} {indices : List Nat}
      {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
      {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
      {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
      {innerFuel : Nat} {innerDecl : FunDecl .impure} {innerNext : Code .impure}
      {innerSw : Source.Ownership.ResetSwitch} {innerToken innerFlag : Param .impure}
      {innerOwned : List FVarId} {innerIndices : List Nat}
      {innerReuseJoin : FunDecl .impure} {innerTypeName : Name} {innerResultType : Expr}
      {innerAlternatives : List (Alt .impure)} {innerRsw : Source.Ownership.ReuseSwitch}
      {innerReuseFuel : Nat} {innerZ : Param .impure}
      {innerConsumed innerRestOwned : List FVarId} {innerPairs : List (FVarId × Nat)}
      {lets : List (LetDecl .impure)} {holderPairs : List (FVarId × Nat)} {count : Nat}
      {held innerHeld : List FVarId} {innerCost : Nat}
      (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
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
      (keptPairs : ∀ pair ∈ pairs, pair ∈ sw.masked.zip indices)
      (storedPositions :
        (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
      (fastReorder :
        (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm held)
      (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
      (value : decl.value = lets.foldr (fun declaration code => .let declaration code)
        (.jp innerDecl innerNext))
      (reads : HolderReads innerSw.origin lets holderPairs [] [] innerSw.released innerSw.masked
        innerIndices)
      (nonempty : lets ≠ [])
      (positions : (holderPairs.map Prod.snd).Perm (List.range count))
      (readsFresh : ∀ declaration ∈ lets,
        ∀ other ∈ token.fvarId :: flag.fvarId :: (sw.masked ++ owned),
          other.name ≠ declaration.fvarId.name)
      (holderReorder : (sw.masked ++ owned).Perm (innerSw.origin :: innerOwned))
      (innerSwitch :
        Source.Ownership.resetSwitchOf? innerFuel innerDecl innerNext = some innerSw)
      (innerParams : innerDecl.params.toList = [innerToken, innerFlag])
      (innerTyped : Source.Ownership.resetArmsTyped innerNext = true)
      (innerDeclarationType :
        ∀ {declaration : LetDecl .impure} {rest : Code .impure},
          innerNext = .let declaration rest → declaration.type = ImpureType.uint8)
      (innerDiscriminantType : directContext.localType innerSw.check = some ImpureType.uint8)
      (innerReleasedFresh : ∀ pair ∈ innerSw.released, innerSw.origin.name ≠ pair.1.name ∧
        ∀ other ∈ innerSw.masked ++ innerSw.origin :: innerOwned, other.name ≠ pair.1.name)
      (innerCheckReleased : ∀ pair ∈ innerSw.released, pair.1.name ≠ innerSw.check.name)
      (innerCheckFresh :
        ∀ other ∈ innerSw.masked ++ innerOwned, other.name ≠ innerSw.check.name)
      (innerTokenFresh : ∀ other ∈ innerSw.masked ++ innerSw.origin :: innerOwned,
        other.name ≠ innerToken.fvarId.name)
      (innerFlagFresh : ∀ other ∈ innerSw.masked ++ innerSw.origin :: innerOwned,
        other.name ≠ innerFlag.fvarId.name)
      (innerDistinct : innerToken.fvarId.name ≠ innerFlag.fvarId.name)
      (outerFresh : ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
        other.name ≠ innerSw.check.name ∧ other.name ≠ innerToken.fvarId.name ∧
          other.name ≠ innerFlag.fvarId.name ∧
          ∀ pair ∈ innerSw.released, other.name ≠ pair.1.name)
      (innerPre :
        ResetHeldReady certified program runtime primitives directContext caller (fun _ => none)
          innerToken.fvarId innerFlag.fvarId
          (innerSw.masked ++ ((token.fvarId :: flag.fvarId :: sw.masked) ++ innerOwned))
          (.jp innerReuseJoin
            (.cases (.mk innerTypeName innerResultType innerFlag.fvarId ⟨innerAlternatives⟩)))
          [] (innerSw.masked ++ innerOwned) innerDecl.value innerHeld innerCost)
      (innerReuseSwitch :
        Source.Ownership.reuseSwitchOf? innerReuseFuel innerToken.fvarId innerAlternatives =
          some innerRsw)
      (innerReuseTarget : innerRsw.target = innerReuseJoin.fvarId)
      (innerReuseParams : innerReuseJoin.params.toList = [innerZ])
      (innerFlagType : directContext.localType innerFlag.fvarId = some ImpureType.uint8)
      (innerReference :
        ¬(innerRsw.info.size = 0 && innerRsw.info.usize = 0 && innerRsw.info.ssize = 0))
      (innerFits : ∀ y ∈ innerRsw.scalars, ScalarSlotFits y.1)
      (innerConsumedArgs :
        innerRsw.args = innerConsumed.map fun id => (.fvar id : Arg .impure))
      (innerConsumedTypes :
        ∀ id ∈ innerConsumed, ∃ type, directContext.localType id = some type ∧
          Direct.isObjectType type = true)
      (innerSlowReorder : innerHeld.Perm (innerConsumed ++ innerRestOwned))
      (innerAllocFresh : ∀ other ∈ innerRestOwned, other.name ≠ innerRsw.alloc.fvarId.name)
      (innerKeptPairs : ∀ pair ∈ innerPairs, pair ∈ innerSw.masked.zip innerIndices)
      (innerStoredPositions :
        (innerRsw.stores.map Prod.fst ++ innerPairs.map Prod.snd).Perm
          (List.range innerSw.size))
      (innerFastReorder :
        (reuseStoredLocals innerRsw.stores ++ (innerPairs.map Prod.fst ++ innerRestOwned)).Perm
          innerHeld)
      (innerZFresh : ∀ other ∈ innerRestOwned, other.name ≠ innerZ.fvarId.name)
      (reuseFresh : ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
        other.name ≠ innerRsw.alloc.fvarId.name ∧ other.name ≠ innerZ.fvarId.name)
      (ownedAllocFresh : ∀ other ∈ innerOwned, other.name ≠ innerRsw.alloc.fvarId.name)
      (restKept : ∀ id ∈ innerRestOwned, id ∈ innerOwned)
      (innerSteps :
        ResetHeldReady certified program runtime primitives directContext caller signatures
          token.fvarId flag.fvarId sw.masked
          (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))
          [] (innerZ.fvarId :: innerRestOwned) innerReuseJoin.value held cost)
      (literalRefinement :
        ¬(innerDecl.value = .jp innerReuseJoin (.cases (.mk innerTypeName innerResultType
            innerFlag.fvarId ⟨innerAlternatives⟩)) ∧
          innerReuseJoin.value =
            .jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩))) →
          CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (entry :
        ∀ state, fact state → (CoveredFact frame (sw.origin :: owned) state ∧
          ResetPositions sw.origin sw.released sw.masked indices state ∧
          ObjectLocalsBoxed directContext (sw.masked ++ owned) state) ∧
          HolderFields innerSw.origin count state)
      (bodyReady :
        CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls headroom
          (CoveredFact frame (z.fvarId :: restOwned)) reuseJoin.value) :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls
        (headroom + cost + innerCost + innerSw.masked.length + sw.masked.length) fact
        (.jp decl next)

  /-- A reset block of `x` whose body, after the field reads `lets` of a masked local `h` of the
  block (`reads`), is a chain of reset blocks nested at any depth, the first of `h` and each next
  one of a field local of the block around it, whose innermost block runs held steps and whose
  reuse body is the reuse switch of the block of `x` (`inner`, `NestedResetReady` at the token,
  flag and field locals of the block of `x`), entered at the covered fact of `x :: owned`, the
  field positions of `x`, `HolderFields h count` and the fact `innerPre` of the chain (`entry`),
  which each write of a local named by no local of `masked ++ owned` and each count erasure keep:
  ready from `innerHeadroom + masked.length` when `body` is ready from `headroom` at the covered
  fact of `z :: restOwned`. -/
  | resetReuseNestedChain {headroom innerHeadroom : Nat}
      {fact : CertiLean.Runtime.State → Prop} (allowed : resetCalls = true) {fuel : Nat}
      {decl : FunDecl .impure} {next : Code .impure} {sw : Source.Ownership.ResetSwitch}
      {token flag : Param .impure} {owned : List FVarId} {indices : List Nat}
      {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
      {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
      {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
      {lets : List (LetDecl .impure)} {innerBlock : Code .impure} {innerOrigin : FVarId}
      {innerReleased holderPairs : List (FVarId × Nat)}
      {innerMasked innerOwned guarded held : List FVarId} {innerIndices : List Nat}
      {count : Nat} {innerPre : CertiLean.Runtime.State → Prop}
      {innerBodyJoins : JoinEnv → JoinEnv}
      (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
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
      (value : decl.value = lets.foldr (fun declaration code => .let declaration code) innerBlock)
      (reads :
        HolderReads innerOrigin lets holderPairs [] [] innerReleased innerMasked innerIndices)
      (nonempty : lets ≠ [])
      (positions : (holderPairs.map Prod.snd).Perm (List.range count))
      (readsFresh : ∀ declaration ∈ lets,
        ∀ other ∈ token.fvarId :: flag.fvarId :: (sw.masked ++ owned),
          other.name ≠ declaration.fvarId.name)
      (innerPreWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
          {value : CertiLean.Runtime.Value}, innerPre state →
        (∀ other ∈ sw.masked ++ owned, other.name ≠ localId.name) →
          innerPre (state.write localId value))
      (innerPreErasure : ∀ {state later : CertiLean.Runtime.State}, innerPre state →
        later.CountErasure state → innerPre later)
      (holderReorder : (sw.masked ++ owned).Perm (innerOrigin :: innerOwned))
      (inner :
        NestedResetReady certified program runtime primitives directContext caller innerHeadroom
          token.fvarId flag.fvarId sw.masked guarded innerOrigin innerReleased innerMasked
          innerIndices innerOwned innerPre innerBlock innerBodyJoins headroom held
          (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩))))
      (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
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
      (keptPairs : ∀ pair ∈ pairs, pair ∈ sw.masked.zip indices)
      (storedPositions :
        (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
      (fastReorder :
        (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm held)
      (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
      (entry :
        ∀ state, fact state → (CoveredFact frame (sw.origin :: owned) state ∧
          ResetPositions sw.origin sw.released sw.masked indices state ∧
          ObjectLocalsBoxed directContext (sw.masked ++ owned) state) ∧
          HolderFields innerOrigin count state ∧ innerPre state)
      (bodyReady :
        CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls headroom
          (CoveredFact frame (z.fvarId :: restOwned)) reuseJoin.value) :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls
        (innerHeadroom + sw.masked.length) fact (.jp decl next)

/-- A reset block of `x` whose body, after the field reads `lets` of a masked local `h` of the
block (`reads`), is the reset block of `h`, whose reuse body is the reuse switch of the block of
`x`: `jp resetjp t f := (lets; jp resetjp' t' f' := (jp reusejp' z' := (jp reusejp z := body;
cases f ...); cases f' ...); next'); next`, entered at the covered fact of `x :: owned`, the
field positions of `x` and `HolderFields h count` (`entry`), with the premises of the two blocks
as in `JumpStructuralEnvironment.countedCoveredResetHolderJoinRecursive`: ready from
`headroom + masked'.length + masked.length` when `body` is ready from `headroom` at the covered
fact of `z :: restOwned`, for all primitives (`resetReuseNestedHeld` with no step in either
block, which asks no literal premise). -/
theorem CoveredJoinsReadyWith.resetReuseNested
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom : Nat} {resetCalls : Bool}
    {headroom : Nat} {fact : CertiLean.Runtime.State → Prop}
    (allowed : resetCalls = true) {fuel : Nat}
    {decl : FunDecl .impure} {next : Code .impure} {sw : Source.Ownership.ResetSwitch}
    {token flag : Param .impure} {owned : List FVarId} {indices : List Nat}
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    {innerFuel : Nat} {innerDecl : FunDecl .impure} {innerNext : Code .impure}
    {innerSw : Source.Ownership.ResetSwitch} {innerToken innerFlag : Param .impure}
    {innerOwned : List FVarId} {innerIndices : List Nat}
    {innerReuseJoin : FunDecl .impure} {innerTypeName : Name} {innerResultType : Expr}
    {innerAlternatives : List (Alt .impure)} {innerRsw : Source.Ownership.ReuseSwitch}
    {innerReuseFuel : Nat} {innerZ : Param .impure}
    {innerConsumed innerRestOwned : List FVarId} {innerPairs : List (FVarId × Nat)}
    {lets : List (LetDecl .impure)} {holderPairs : List (FVarId × Nat)} {count : Nat}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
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
    (slowReorder : (innerZ.fvarId :: innerRestOwned).Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ sw.masked.zip indices)
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm
        (innerZ.fvarId :: innerRestOwned))
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (value : decl.value = lets.foldr (fun declaration code => .let declaration code)
      (.jp innerDecl innerNext))
    (reads : HolderReads innerSw.origin lets holderPairs [] [] innerSw.released innerSw.masked
      innerIndices)
    (nonempty : lets ≠ [])
    (positions : (holderPairs.map Prod.snd).Perm (List.range count))
    (readsFresh : ∀ declaration ∈ lets,
      ∀ other ∈ token.fvarId :: flag.fvarId :: (sw.masked ++ owned),
        other.name ≠ declaration.fvarId.name)
    (holderReorder : (sw.masked ++ owned).Perm (innerSw.origin :: innerOwned))
    (innerSwitch :
      Source.Ownership.resetSwitchOf? innerFuel innerDecl innerNext = some innerSw)
    (innerParams : innerDecl.params.toList = [innerToken, innerFlag])
    (innerTyped : Source.Ownership.resetArmsTyped innerNext = true)
    (innerDeclarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        innerNext = .let declaration rest → declaration.type = ImpureType.uint8)
    (innerDiscriminantType : directContext.localType innerSw.check = some ImpureType.uint8)
    (innerReleasedFresh : ∀ pair ∈ innerSw.released, innerSw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ innerSw.masked ++ innerSw.origin :: innerOwned, other.name ≠ pair.1.name)
    (innerCheckReleased : ∀ pair ∈ innerSw.released, pair.1.name ≠ innerSw.check.name)
    (innerCheckFresh :
      ∀ other ∈ innerSw.masked ++ innerOwned, other.name ≠ innerSw.check.name)
    (innerTokenFresh : ∀ other ∈ innerSw.masked ++ innerSw.origin :: innerOwned,
      other.name ≠ innerToken.fvarId.name)
    (innerFlagFresh : ∀ other ∈ innerSw.masked ++ innerSw.origin :: innerOwned,
      other.name ≠ innerFlag.fvarId.name)
    (innerDistinct : innerToken.fvarId.name ≠ innerFlag.fvarId.name)
    (outerFresh : ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
      other.name ≠ innerSw.check.name ∧ other.name ≠ innerToken.fvarId.name ∧
        other.name ≠ innerFlag.fvarId.name ∧
        ∀ pair ∈ innerSw.released, other.name ≠ pair.1.name)
    (innerValue :
      innerDecl.value = .jp innerReuseJoin
        (.cases (.mk innerTypeName innerResultType innerFlag.fvarId ⟨innerAlternatives⟩)))
    (innerReuseSwitch :
      Source.Ownership.reuseSwitchOf? innerReuseFuel innerToken.fvarId innerAlternatives =
        some innerRsw)
    (innerReuseTarget : innerRsw.target = innerReuseJoin.fvarId)
    (innerReuseParams : innerReuseJoin.params.toList = [innerZ])
    (innerFlagType : directContext.localType innerFlag.fvarId = some ImpureType.uint8)
    (innerReference :
      ¬(innerRsw.info.size = 0 && innerRsw.info.usize = 0 && innerRsw.info.ssize = 0))
    (innerFits : ∀ y ∈ innerRsw.scalars, ScalarSlotFits y.1)
    (innerConsumedArgs :
      innerRsw.args = innerConsumed.map fun id => (.fvar id : Arg .impure))
    (innerConsumedTypes :
      ∀ id ∈ innerConsumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (innerSlowReorder :
      (innerSw.masked ++ innerOwned).Perm (innerConsumed ++ innerRestOwned))
    (innerAllocFresh : ∀ other ∈ innerRestOwned, other.name ≠ innerRsw.alloc.fvarId.name)
    (innerKeptPairs : ∀ pair ∈ innerPairs, pair ∈ innerSw.masked.zip innerIndices)
    (innerStoredPositions :
      (innerRsw.stores.map Prod.fst ++ innerPairs.map Prod.snd).Perm
        (List.range innerSw.size))
    (innerFastReorder :
      (reuseStoredLocals innerRsw.stores ++ (innerPairs.map Prod.fst ++ innerRestOwned)).Perm
        (innerSw.masked ++ innerOwned))
    (innerZFresh : ∀ other ∈ innerRestOwned, other.name ≠ innerZ.fvarId.name)
    (reuseFresh : ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
      other.name ≠ innerRsw.alloc.fvarId.name ∧ other.name ≠ innerZ.fvarId.name)
    (ownedAllocFresh : ∀ other ∈ innerOwned, other.name ≠ innerRsw.alloc.fvarId.name)
    (restKept : ∀ id ∈ innerRestOwned, id ∈ innerOwned)
    (innerReuseValue :
      innerReuseJoin.value = .jp reuseJoin (.cases (.mk typeName resultType flag.fvarId
        ⟨alternatives⟩)))
    (entry :
      ∀ state, fact state → (CoveredFact frame (sw.origin :: owned) state ∧
        ResetPositions sw.origin sw.released sw.masked indices state ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) state) ∧
        HolderFields innerSw.origin count state)
    (bodyReady :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom
        (CoveredFact frame (z.fvarId :: restOwned)) reuseJoin.value) :
    CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom resetCalls
      (headroom + innerSw.masked.length + sw.masked.length) fact (.jp decl next) :=
  .resetReuseNestedHeld (cost := 0) (innerCost := 0) allowed switch params typed declarationType
    discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct
    reuseSwitch reuseTarget reuseParams flagType reference fits consumedArgs consumedTypes
    slowReorder allocFresh keptPairs storedPositions fastReorder zFresh value reads nonempty
    positions readsFresh holderReorder innerSwitch innerParams innerTyped innerDeclarationType
    innerDiscriminantType innerReleasedFresh innerCheckReleased innerCheckFresh innerTokenFresh
    innerFlagFresh innerDistinct outerFresh (by rw [innerValue]; exact .done) innerReuseSwitch
    innerReuseTarget innerReuseParams innerFlagType innerReference innerFits innerConsumedArgs
    innerConsumedTypes innerSlowReorder innerAllocFresh innerKeptPairs innerStoredPositions
    innerFastReorder innerZFresh reuseFresh ownedAllocFresh restKept
    (by rw [innerReuseValue]; exact .done) (fun no => absurd ⟨innerValue, innerReuseValue⟩ no)
    entry bodyReady

/-- `CoveredJoinsReady … returnType caller signatures frame finalHeadroom headroom fact code`:
`CoveredJoinsReadyWith` with the reset blocks whose reuse switch follows call `let`s
(`resetCalls = true`). -/
abbrev CoveredJoinsReady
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
    (finalHeadroom : Nat) :
    Nat → (CertiLean.Runtime.State → Prop) → Code .impure → Prop :=
  CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
    returnType caller signatures frame finalHeadroom true

/-- Run a covered reset decision to a counted return from its current held and known locals. -/
theorem CoveredResetDecisionFrom.countedReturnRecursive
    {functionDeclaration : Decl .impure}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {returnType : Expr} {finalHeadroom headroom : Nat} {frame : List CertiLean.Runtime.Value}
    {code : Code .impure} {known held : List FVarId}
    {sw : Source.Ownership.ResetSwitch} {token flag : FVarId} {indices : List Nat}
    (projection_eq :
      projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (constructorIncludes :
      ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CoveredCallRuns program runtime projectionIds primitives signatures)
    (around : CertiLean.Runtime.CallContractAround (signatureFlagsCosts signatures)
      (signatureObjects signatures) primitives.call)
    (laws : ∀ name, signatures name ≠ none → ∃ base : Runtime.Primitives,
      CoveredCallRuns program runtime projectionIds base signatures ∧
        ∀ ⦃callee args state later result⦄, primitives.call callee args state later result →
          CertiLean.Runtime.CallImages base.call 3 callee args state later result)
    (deleteHeader : DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime projectionIds
        directContext lowered functionContinuation root)
    (ready : CoveredResetDecisionFrom certified program runtime projectionIds primitives
      directContext returnType lowered.function signatures frame finalHeadroom sw token flag indices
      known held headroom code)
    (bounded : 1 + headroom < 2 ^ 31)
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {sourceJoins : JoinEnv} {clightTail : List Clight.Statement}
    (tailed : Direct.emitJoinPoints directContext code = .ok [] → clightTail = []) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom (fun state =>
        (ResetReuseEntryHeld directContext frame held sw.masked indices sw.size token flag state ∧
          (state.read flag = some (.scalar (.uint8 1)) →
            state.read token = some CertiLean.Runtime.Value.erased)) ∧
        ∀ id ∈ known, state.CountedAt id) code root clightTail := by
  have checkedProgramInput := argumentsEnvironment.checkedProgramInput
  let functionNames := argumentsEnvironment.functionNames
  have compatibility := programNatLiteralTargetCompatibilityAtDeclaration certified argumentsEnvironment.directContext_eq rfl
  have directTarget : directContext.target = Surface.TargetModel.lp64 := compatibility.target_eq
  refine ResetDecisionReady.countedRecursive (callContinuation := executionContinuation.callContinuation)
    around argumentsEnvironment header literalRefinement includes decrementRefinement
    checkedProgramInput decrementHeader functionNames projection_eq incrementHeader directTarget
    certificate composites_eq compatibility setterIncludes setters littleEndian constructorIncludes
    objectSetHeader laws deleteHeader ready ?_ ?_ bounded rfl tailed
  · intro live budget code leaf leafBound continuation tail same _
    cases leaf with
    | @join reuseDecl _ _ _ _ _ param _ _ _ reuseSwitch target reuseParams byte
        reference fits args types slow allocFresh kept positions fast fresh ready =>
      refine LocatedEntryRelation.countedHeldReuseJoinCountedRecursive constructorIncludes
        setterIncludes argumentsEnvironment objectSetHeader tagHeader setters littleEndian
        compatibility header structural reuseSwitch target reuseParams byte reference
        leafBound fits args types slow allocFresh kept positions fast fresh ?_
      intro childCont childCall _ _ _ _ childLowering
      have stores := ScalarSetChain.strip_chain param.fvarId reuseDecl.value
      refine ScalarSetChain.coveredCountedRecursive setterIncludes argumentsEnvironment
        setters littleEndian stores (.inr ready.1) (fun tailed => ?_)
        childLowering.lowering.clightJoins_eq_nil
      rw [tailed (stores.emitJoinPoints_eq.symm.trans ready.1)]
      have returned := CoveredRunReady.countedReturnRecursive
        (executionContinuation := childCont) (sourceJoins := sourceJoins.insert reuseDecl) (sourceResult := sourceResult)
        (functionContinuation := functionContinuation) (targetLocals := targetLocals)
        (rootAllocation := rootAllocation) (reserved := reserved) (rootMemory := rootMemory)
        checkedProgramInput directTarget functionNames compatibility runs ready.2 leafBound root
      unfold CountedReturnRecursive at returned
      rw [childCall, same] at returned
      exact returned
  ·
    intro live budget code leaf leafBound continuation tail same tailed
    obtain rfl := tailed leaf.1
    have returned := CoveredRunReady.countedReturnRecursive
      (executionContinuation := continuation) (sourceJoins := sourceJoins)
      (sourceResult := sourceResult) (functionContinuation := functionContinuation)
      (targetLocals := targetLocals) (rootAllocation := rootAllocation)
      (reserved := reserved) (rootMemory := rootMemory) checkedProgramInput directTarget
      functionNames compatibility runs leaf.2 leafBound root
    unfold CountedReturnRecursive at returned
    rw [same] at returned
    exact returned

/-- Dispatch on a constructor in a runtime that contains the object-tag header. Each arm
continues before its own join points, with the selected alternative and the preserved premises. -/
theorem ObjectTagLayer.countedJoinsOfShape
    {lowered : ToClight.LoweredFunction} {functionContinuation executionContinuation targetLocals}
    {rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation}
    {typeName resultType discriminant alternatives discriminantType headroom}
    {fact : Runtime.State → Prop} {extra clightTail root}
    (layer : ObjectTagLayer program runtime)
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (absent : targetLocals layer.ids.objectTag = none)
    (lookup : directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    (shape : ∀ state value, fact state → state.read discriminant = some value →
      ObjectTagDiscriminant state value)
    (arms : ∀ alt ∈ (alternatives : List (Alt .impure)),
      ∀ {surface initial final clight} (lowering : EmittedCodeLowering directContext
          LP64ClightContext.context alt.getCode surface initial final clight)
        (arm : ClightSemantics.Continuation (clightModel program runtime)),
        arm.callContinuation = executionContinuation.callContinuation →
        (caseAlternativesUseSwitch alternatives = false →
          arm = ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation) →
        LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
          projectionIds directContext lowered functionContinuation arm targetLocals rootAllocation
          sourceJoins sourceResult resultRelation alt.getCode lowering.clightJoins root
          (CountsReady headroom :: (fun _ state _ => fact state ∧
            AltSelected primitives discriminant alt state) :: extra))
    (keeps : ∀ premise ∈ extra, KeepsPreserveTarget premise := by intro _ member; cases member) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) clightTail root
      (CountsReady headroom :: (fun _ state _ => fact state) :: extra) := by
  obtain ⟨includes, ids, slice, identifier, leanObjectType⟩ := layer
  obtain ⟨base, runtime_eq⟩ : ∃ base, runtime = IsScalarRuntimeLayer.extend base :=
    ⟨runtime, (IsScalarRuntimeLayer.extend_eq_of_includes includes).symm⟩
  subst runtime_eq
  exact LocatedEntryRelation.countedObjectTagJoinsRecursive slice identifier leanObjectType
    compatibility absent lookup objectType (.of_shape slice shape) arms keeps

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**Soundness of `CoveredJoinsReady`, for all programs.** At every runtime with the object-tag layer
`layer` whose `lean_obj_tag` is not shadowed by a local (`objectTagAbsent`) and with the header
premises of `JumpStructuralEnvironment.countedCoveredResetReuseJoinRecursive`, under the structural
environment `structural` of the lexical root `root`, a `CoveredJoinsReadyWith` body (at every
`resetCalls`) has the counted simulation from `headroom` to `finalHeadroom`
(`CountedReturnRecursive`) at the fact `fact`, before every Clight tail `clightTail` that is empty
when the body emits no join point (`tailed`), when the calls of the names of `signatures` are
`CoveredCallRuns` (`runs`) and the count 1 has room for `headroom` (`bounded`):
`CoveredCasesReady.countedReturnRecursive` at each ready body (whose tail is empty),
`countedObjectTagJoinsRecursive` at each `cases` (each arm before its own join points, under every
continuation with the same call continuation, `EmittedCodeLowering.clightJoins_eq_nil`),
`countedProjectionLetRecursive` at each field read (a `let` emits the join points of its rest),
`countedCoveredResetReuseJoinRecursive` at each reset block (its reuse body before its own join
points, under every continuation with the same call continuation), and
`countedCoveredResetCallsJoinRecursive` at each reset block with call `let`s, which is ready only
when `resetCalls = true` and whose calls need, then, the laws `ResetCallLaws` (`laws`), and
`countedIncRecursive` at each `inc` and `countedDecCallRecursive` at each `dec` (both emit the join
points of their rest), `countedCoveredResetNestedJoinRecursive` at each reset block nested in
the body of an enclosing one (its reuse body before the four join points it is declared under),
`countedCoveredResetHolderHeldJoinWith` at each reset block whose body is a reset block of
one of its masked locals after field reads of it, `LocatedRecursiveWith.scalarIfJoins` at each
`cases` on a byte (each arm before its own join points, under the continuation of the `if`), and
`countedCoveredResetArmsRecursive` at each `resetArms` block, at the induction hypotheses of its
reuse tail and of the body of its second join point; the stores into `z` at the front of the reuse
body of `resetReuseHeld` and `resetArms` are `ScalarSetChain.coveredCountedRecursive`, so the
reuse block is `countedCoveredResetHeldJoinCountedRecursive` and
`countedHeldReuseJoinCountedRecursive`. -/
theorem CoveredJoinsReady.countedReturnRecursive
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
    (ready :
      CoveredJoinsReadyWith certified program runtime ids.release.projection primitives
        directContext returnType lowered.function signatures frame finalHeadroom resetCalls headroom
        fact code)
    (bounded : 1 + headroom < 2 ^ 31)
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {sourceJoins : JoinEnv} {clightTail : List Clight.Statement}
    (tailed : Direct.emitJoinPoints directContext code = .ok [] → clightTail = []) :
    CountedReturnRecursive program runtime primitives ids.release.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom fact code root clightTail := by
  induction ready generalizing executionContinuation sourceJoins clightTail with
  | cases ready joinPoints implies =>
      obtain rfl := tailed joinPoints
      have body :=
        CoveredCasesReady.countedReturnRecursive (functionContinuation := functionContinuation)
          (executionContinuation := executionContinuation) (targetLocals := targetLocals)
          (rootAllocation := rootAllocation) (reserved := reserved) (rootMemory := rootMemory)
          (sourceJoins := sourceJoins) (sourceResult := sourceResult) checkedProgramInput
          directTarget functionNames compatibility runs layer objectTagAbsent ready bounded root
      intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts held
        sourceTyped rootExtension rootFrame execution
      exact body reservedValid rootAvoids rootBelow localsUnreserved located counts
        (implies _ held) sourceTyped rootExtension rootFrame execution
  | objectCases discriminantLookup objectType discriminantShape _ _ ih =>
      unfold CountedReturnRecursive CountedLocatedRecursiveWith
      exact layer.countedJoinsOfShape compatibility objectTagAbsent discriminantLookup objectType
        discriminantShape
        (by
          intro alternative member _ _ _ _ lowering armContinuation same _
          have arm :=
            ih alternative member (bounded := bounded) (executionContinuation := armContinuation)
              (sourceJoins := sourceJoins) (clightTail := lowering.clightJoins)
              (tailed := lowering.clightJoins_eq_nil)
          unfold CountedReturnRecursive CountedLocatedRecursiveWith at arm
          rw [same] at arm
          exact arm)
  | projection valueShape objectType factWrite _ ih =>
      have next :=
        ih (bounded := bounded) (executionContinuation := executionContinuation)
          (sourceJoins := sourceJoins) (clightTail := clightTail)
          (tailed := fun joins => tailed (by simpa only [Direct.emitJoinPoints] using joins))
      unfold CountedReturnRecursive at next ⊢
      rw [projection_eq] at next ⊢
      exact LocatedEntryRelation.countedProjectionLetRecursive certificate composites_eq
        functionNames compatibility valueShape objectType factWrite next
  | @resetReuse headroom fact fuel decl next sw token flag owned indices reuseJoin typeName
      resultType alternatives rsw reuseFuel z consumed restOwned pairs lets masked' owned' indices'
      switch value chain literals params typed declarationType discriminantType releasedFresh
      checkReleased checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget reuseParams
      flagType reference fits consumedArgs consumedTypes slowReorder allocFresh keptPairs
      storedPositions fastReorder zFresh entry _ ih =>
      have block :=
        JumpStructuralEnvironment.countedCoveredResetReuseJoinRecursive (certified := certified)
          (executionContinuation := executionContinuation) (targetLocals := targetLocals)
          (rootAllocation := rootAllocation) (reserved := reserved) (rootMemory := rootMemory)
          (sourceJoins := sourceJoins) (sourceResult := sourceResult) (clightTail := clightTail)
          (headroom := headroom) (resultRelation :=
            FramedResultRelation reserved rootMemory returnType
              (CountedResultRelation program runtime primitives
                ids.release.projection executionContinuation.callContinuation targetLocals
                rootAllocation finalHeadroom))
          projection_eq certificate composites_eq includes decrementRefinement
          checkedProgramInput directTarget exclusive objectLayout namesNodup incrementHeader
          decrementHeader functionNames compatibility argumentsEnvironment header
          constructorIncludes setterIncludes objectSetHeader tagHeader setters littleEndian
          structural switch value chain literals params typed declarationType discriminantType
          releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct reuseSwitch
          reuseTarget reuseParams flagType reference (by omega) fits consumedArgs consumedTypes
          slowReorder allocFresh keptPairs storedPositions fastReorder zFresh
          (by
            intro bodyContinuation bodyCall _ _ _ _ bodyLowering
            have body :=
              ih (bounded := by omega) (executionContinuation := bodyContinuation)
                (sourceJoins := (sourceJoins.insert decl).insert reuseJoin)
                (clightTail := bodyLowering.lowering.clightJoins)
                (tailed := bodyLowering.lowering.clightJoins_eq_nil)
            unfold CountedReturnRecursive CountedLocatedRecursiveWith at body
            rw [bodyCall] at body
            exact body)
      intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts held
        sourceTyped rootExtension rootFrame execution
      exact block reservedValid rootAvoids rootBelow localsUnreserved located counts
        ⟨(entry _ held).1, fun _ _ => (entry _ held).2.1, (entry _ held).2.2⟩ sourceTyped
        rootExtension rootFrame execution
  | @resetReuseCalls headroom cost fact fuel decl next sw token flag owned indices reuseJoin
      typeName resultType alternatives rsw reuseFuel z consumed restOwned pairs lets callLets
      masked' owned' heldLocals indices' allowed switch value chain literals calls bodyLiterals
      namesFresh params typed declarationType discriminantType releasedFresh checkReleased
      checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget reuseParams flagType
      reference fits consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions
      fastReorder zFresh entry _ ih =>
      obtain ⟨basePrimitives, baseRuns, images, around⟩ := laws allowed
      have block :=
        JumpStructuralEnvironment.countedCoveredResetCallsJoinRecursive (certified := certified)
          (executionContinuation := executionContinuation) (targetLocals := targetLocals)
          (rootAllocation := rootAllocation) (reserved := reserved) (rootMemory := rootMemory)
          (sourceJoins := sourceJoins) (sourceResult := sourceResult) (clightTail := clightTail)
          (headroom := headroom) (resultRelation :=
            FramedResultRelation reserved rootMemory returnType
              (CountedResultRelation program runtime primitives
                ids.release.projection executionContinuation.callContinuation targetLocals
                rootAllocation finalHeadroom))
          projection_eq certificate composites_eq includes decrementRefinement
          checkedProgramInput directTarget exclusive objectLayout namesNodup incrementHeader
          decrementHeader functionNames compatibility argumentsEnvironment header
          constructorIncludes setterIncludes objectSetHeader tagHeader setters littleEndian
          structural baseRuns images around switch value chain literals calls bodyLiterals
          namesFresh params typed declarationType discriminantType releasedFresh checkReleased
          checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget reuseParams flagType
          reference (by omega) fits consumedArgs consumedTypes slowReorder allocFresh keptPairs
          storedPositions fastReorder zFresh
          (by
            intro bodyContinuation bodyCall _ _ _ _ bodyLowering
            have body :=
              ih (bounded := by omega) (executionContinuation := bodyContinuation)
                (sourceJoins := (sourceJoins.insert decl).insert reuseJoin)
                (clightTail := bodyLowering.lowering.clightJoins)
                (tailed := bodyLowering.lowering.clightJoins_eq_nil)
            unfold CountedReturnRecursive CountedLocatedRecursiveWith at body
            rw [bodyCall] at body
            exact body)
      intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts held
        sourceTyped rootExtension rootFrame execution
      exact block reservedValid rootAvoids rootBelow localsUnreserved located counts
        (entry _ held) sourceTyped rootExtension rootFrame execution
  | @resetReuseHeld headroom cost fact fuel decl next sw token flag owned indices reuseJoin
      typeName resultType alternatives rsw reuseFuel z consumed restOwned pairs lets afterLets
      masked' owned' heldLocals indices' reuseTail allowed switch value chain literals steps
      literalRefinement params typed declarationType discriminantType releasedFresh checkReleased
      checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget reuseParams flagType
      reference fits consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions
      fastReorder zFresh entry stores storesJoins _ ih =>
      obtain ⟨basePrimitives, baseRuns, images, around⟩ := laws allowed
      have block :=
        JumpStructuralEnvironment.countedCoveredResetHeldJoinCountedRecursive
          (certified := certified)
          (executionContinuation := executionContinuation) (targetLocals := targetLocals)
          (rootAllocation := rootAllocation) (reserved := reserved) (rootMemory := rootMemory)
          (sourceJoins := sourceJoins) (sourceResult := sourceResult) (clightTail := clightTail)
          (headroom := headroom) (frame := frame) (resultRelation :=
            FramedResultRelation reserved rootMemory returnType
              (CountedResultRelation program runtime primitives
                ids.release.projection executionContinuation.callContinuation targetLocals
                rootAllocation finalHeadroom))
          projection_eq certificate composites_eq includes decrementRefinement
          checkedProgramInput directTarget exclusive objectLayout namesNodup incrementHeader
          decrementHeader functionNames compatibility argumentsEnvironment header
          constructorIncludes setterIncludes objectSetHeader tagHeader setters littleEndian
          structural baseRuns images around switch value chain literals steps literalRefinement
          params typed declarationType discriminantType releasedFresh checkReleased
          checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget reuseParams flagType
          reference (by omega) fits consumedArgs consumedTypes slowReorder allocFresh keptPairs
          storedPositions fastReorder zFresh
          (by
            intro bodyContinuation bodyCall _ _ _ _ bodyLowering
            refine ScalarSetChain.coveredCountedRecursive setterIncludes argumentsEnvironment
              setters littleEndian stores storesJoins (fun tailTailed => ?_)
              bodyLowering.lowering.clightJoins_eq_nil
            have body :=
              ih (bounded := by omega) (executionContinuation := bodyContinuation)
                (sourceJoins := (sourceJoins.insert decl).insert reuseJoin)
                (clightTail := _) (tailed := tailTailed)
            unfold CountedReturnRecursive at body
            rw [bodyCall] at body
            exact body)
      intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts held
        sourceTyped rootExtension rootFrame execution
      exact block reservedValid rootAvoids rootBelow localsUnreserved located counts
        (entry _ held) sourceTyped rootExtension rootFrame execution
  | @resetDecision room fuel fact decl next sw token flag indices owned allowed deleteHeader
      literalRefinement switch params typed declarationType discriminantType releasedFresh
      checkReleased checkFresh tokenFresh flagFresh distinct entry tree =>
      obtain ⟨deleteHeader⟩ := deleteHeader
      obtain ⟨basePrimitives, baseRuns, images, around⟩ := laws allowed
      let result := FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime primitives
          ids.release.projection executionContinuation.callContinuation targetLocals rootAllocation
          finalHeadroom)
      have block := JumpStructuralEnvironment.countedCoveredResetEntryCellsErasedRecursive
        (certified := certified) (cells := []) (guarded := []) (keep := fun _ => True)
        (headroom := room) (indices := indices) (resultRelation := result) (frame := frame)
        (sourceJoins := sourceJoins) (sourceResult := sourceResult) (clightTail := clightTail)
        (executionContinuation := executionContinuation) (reserved := reserved)
        (rootMemory := rootMemory) (rootAllocation := rootAllocation) (targetLocals := targetLocals)
        projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
        directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader functionNames
        compatibility argumentsEnvironment header structural switch params typed declarationType
        discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct
        nofun nofun (fun _ _ => trivial) (fun _ _ _ => trivial)
        (by
          intro bodyCont bodyCall _ _ _ _ lowering
          have decision := CoveredResetDecisionFrom.countedReturnRecursive (sw := sw)
            (executionContinuation := bodyCont) (sourceJoins := sourceJoins.insert decl)
            (sourceResult := sourceResult) (reserved := reserved) (rootMemory := rootMemory)
            (rootAllocation := rootAllocation) (targetLocals := targetLocals)
            projection_eq certificate composites_eq includes decrementRefinement incrementHeader decrementHeader
            argumentsEnvironment header constructorIncludes setterIncludes objectSetHeader tagHeader
            setters littleEndian runs around (fun _ _ => ⟨basePrimitives, baseRuns, images⟩)
            deleteHeader literalRefinement structural tree (by omega) lowering.lowering.clightJoins_eq_nil
          unfold CountedReturnRecursive at decision
          rw [bodyCall] at decision
          intro valid avoids below unreserved _ _ _ _ _ located counts holds
          exact decision valid avoids below unreserved located counts ⟨⟨holds.1, holds.2.2⟩, nofun⟩)
      intro valid avoids below unreserved _ _ _ _ _ located counts holds
      obtain ⟨covered, positions, boxed⟩ := entry _ holds
      exact block valid avoids below unreserved located counts
        ⟨⟨ResetCellsFact.nil_iff.mpr covered, positions, boxed⟩, trivial⟩
  | increment _ small transport _ ih =>
      have next :=
        ih (bounded := by omega) (executionContinuation := executionContinuation)
          (sourceJoins := sourceJoins) (clightTail := clightTail)
          (tailed := fun joins => tailed (by simpa only [Direct.emitJoinPoints] using joins))
      unfold CountedReturnRecursive at next ⊢
      exact LocatedEntryRelation.countedIncRecursive includes checkedProgramInput incrementHeader
        directTarget functionNames small transport next
  | decrement _ live transport _ ih =>
      have next :=
        ih (bounded := bounded) (executionContinuation := executionContinuation)
          (sourceJoins := sourceJoins) (clightTail := clightTail)
          (tailed := fun joins => tailed (by simpa only [Direct.emitJoinPoints] using joins))
      unfold CountedReturnRecursive at next ⊢
      exact LocatedEntryRelation.countedDecCallRecursive includes decrementRefinement
        checkedProgramInput decrementHeader functionNames live transport next
  | decrementKnown _ fit live transport _ ih =>
      have next :=
        ih (bounded := bounded) (executionContinuation := executionContinuation)
          (sourceJoins := sourceJoins) (clightTail := clightTail)
          (tailed := fun joins => tailed (by simpa only [Direct.emitJoinPoints] using joins))
      unfold CountedReturnRecursive at next ⊢
      exact LocatedEntryRelation.countedOfTrueStep
        (LocatedEntryRelation.countedDecKnownCallRecursiveWith (certified := certified) includes
          decrementRefinement checkedProgramInput decrementHeader directTarget functionNames fit
          live transport (extra := fun _ _ _ => True)
          (by unfold KeepsDecrement; intros; trivial) (by unfold KeepsRelease; intros; trivial)
          (by unfold KeepsErase; intros; trivial) (by unfold KeepsFree; intros; trivial)
          (by unfold KeepsPreserveTarget; intros; trivial) (fun freed => nomatch freed))
        next
  | @resetNested headroom fact allowed fuel decl next sw token flag owned indices switch params
      typed declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh
      flagFresh distinct shapes boxedLocals guardedFresh read index count layouts innerFuel
      innerDecl innerNext inner innerToken innerFlag innerOwned value readValue readType member
      sized positions reorder sub readFresh readTokenFresh readFlagFresh innerSwitch innerMasked
      innerParams innerTyped innerDeclarationType innerDiscriminantType innerReleasedFresh
      innerCheckReleased innerCheckFresh innerTokenFresh innerFlagFresh innerDistinct outerFresh
      innerReuse innerTypeName innerResultType innerAlternatives innerRsw innerReuseFuel innerZ
      innerConsumed innerRest innerPairs innerValue innerReuseSwitch innerReuseTarget
      innerReuseParams innerFlagType innerReference innerFits innerConsumedArgs innerConsumedTypes
      innerSlowReorder innerAllocFresh innerKeptPairs innerStoredPositions innerFastReorder
      innerZFresh innerReuseFresh innerOwnedAllocFresh innerRestKept reuseJoin typeName resultType
      alternatives rsw reuseFuel z consumed restOwned pairs innerReuseValue reuseSwitch reuseTarget
      reuseParams flagType reference fits consumedArgs consumedTypes slowReorder allocFresh
      keptPairs storedPositions fastReorder zFresh entry _ ih =>
      have block :=
        JumpStructuralEnvironment.countedCoveredResetNestedJoinRecursive (certified := certified)
          (executionContinuation := executionContinuation) (targetLocals := targetLocals)
          (rootAllocation := rootAllocation) (reserved := reserved) (rootMemory := rootMemory)
          (sourceJoins := sourceJoins) (sourceResult := sourceResult) (clightTail := clightTail)
          (headroom := headroom) (resultRelation :=
            FramedResultRelation reserved rootMemory returnType
              (CountedResultRelation program runtime primitives
                ids.release.projection executionContinuation.callContinuation targetLocals
                rootAllocation finalHeadroom))
          projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
          directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader
          functionNames compatibility argumentsEnvironment header structural switch params typed
          declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh
          flagFresh distinct guardedFresh value readValue readType member sized positions reorder
          sub readFresh readTokenFresh readFlagFresh innerSwitch innerMasked innerParams innerTyped
          innerDeclarationType innerDiscriminantType innerReleasedFresh innerCheckReleased
          innerCheckFresh innerTokenFresh innerFlagFresh innerDistinct outerFresh
          constructorIncludes setterIncludes objectSetHeader tagHeader setters littleEndian
          innerValue innerReuseSwitch innerReuseTarget innerReuseParams innerFlagType innerReference
          (by omega) innerFits innerConsumedArgs innerConsumedTypes innerSlowReorder innerAllocFresh
          innerKeptPairs innerStoredPositions innerFastReorder innerZFresh innerReuseFresh
          innerOwnedAllocFresh innerRestKept innerReuseValue reuseSwitch reuseTarget reuseParams
          flagType reference fits consumedArgs consumedTypes slowReorder allocFresh keptPairs
          storedPositions fastReorder zFresh
          (by
            intro bodyContinuation bodyCall _ _ _ _ bodyLowering
            have body :=
              ih (bounded := by omega) (executionContinuation := bodyContinuation)
                (sourceJoins :=
                  (((sourceJoins.insert decl).insert innerDecl).insert innerReuse).insert reuseJoin)
                (clightTail := bodyLowering.lowering.clightJoins)
                (tailed := bodyLowering.lowering.clightJoins_eq_nil)
            unfold CountedReturnRecursive CountedLocatedRecursiveWith at body
            rw [bodyCall] at body
            exact body)
      intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts held
        sourceTyped rootExtension rootFrame execution
      exact block reservedValid rootAvoids rootBelow localsUnreserved located counts
        (entry _ held) sourceTyped rootExtension rootFrame execution
  | scalarCases _ discriminantType route _ ih =>
      unfold CountedReturnRecursive CountedLocatedRecursiveWith
      exact LocatedRecursiveWith.scalarIfJoins compatibility discriminantType route
        (by
          intro alternative member _ _ _ _ lowering
          have arm :=
            ih alternative member (bounded := bounded)
              (executionContinuation :=
                ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
              (sourceJoins := sourceJoins) (clightTail := lowering.clightJoins)
              (tailed := lowering.clightJoins_eq_nil)
          unfold CountedReturnRecursive CountedLocatedRecursiveWith at arm
          rw [ClightSemantics.Continuation.callContinuation_afterSourceSeq] at arm
          exact arm)
  | @resetArms headroom cost fact fuel decl next sw token flag owned indices reuseJoin keepJoin
      deleteJoin typeName resultType alternatives rsw reuseFuel z consumed restOwned pairs lets
      afterLets arms masked' owned' heldLocals indices' reuseTail allowed switch value keepValue
      keepParams deleteParams joinsDistinct armsReady deleteHeader chain literals steps
      literalRefinement params typed declarationType discriminantType releasedFresh checkReleased
      checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget reuseParams flagType
      reference fits consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions
      fastReorder zFresh entry stores storesJoins _ _ ih deleteIh =>
      exact JumpStructuralEnvironment.countedCoveredResetArmsRecursive projection_eq certificate
        composites_eq includes decrementRefinement checkedProgramInput directTarget exclusive
        objectLayout namesNodup incrementHeader decrementHeader functionNames compatibility
        argumentsEnvironment header constructorIncludes setterIncludes objectSetHeader tagHeader
        setters littleEndian (laws allowed) structural switch value keepValue keepParams
        deleteParams joinsDistinct armsReady deleteHeader chain literals steps literalRefinement
        params typed declarationType discriminantType releasedFresh checkReleased checkFresh
        tokenFresh flagFresh distinct reuseSwitch reuseTarget reuseParams flagType reference fits
        consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder
        zFresh entry stores storesJoins bounded
        (fun {_} _ {_} tailed => ih (bounded := by omega) (tailed := tailed))
        (fun {_} _ {_} tailed => deleteIh (bounded := by omega) (tailed := tailed))
  | @resetReuseNestedHeld headroom cost fact allowed fuel decl next sw token flag owned indices
      reuseJoin typeName resultType alternatives rsw reuseFuel z consumed restOwned pairs innerFuel
      innerDecl innerNext innerSw innerToken innerFlag innerOwned innerIndices innerReuseJoin
      innerTypeName innerResultType innerAlternatives innerRsw innerReuseFuel innerZ
      innerConsumed innerRestOwned innerPairs lets holderPairs count heldLocals innerHeld
      innerCost switch params typed
      declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh
      flagFresh distinct reuseSwitch reuseTarget reuseParams flagType reference fits
      consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder
      zFresh value reads nonempty positions readsFresh holderReorder innerSwitch innerParams
      innerTyped innerDeclarationType innerDiscriminantType innerReleasedFresh
      innerCheckReleased innerCheckFresh innerTokenFresh innerFlagFresh innerDistinct
      outerFresh innerPre innerReuseSwitch innerReuseTarget innerReuseParams innerFlagType
      innerReference innerFits innerConsumedArgs innerConsumedTypes innerSlowReorder
      innerAllocFresh innerKeptPairs innerStoredPositions innerFastReorder innerZFresh
      reuseFresh ownedAllocFresh restKept innerSteps literalRefinement entry _ ih =>
      by_cases done :
          innerDecl.value = .jp innerReuseJoin
              (.cases (.mk innerTypeName innerResultType innerFlag.fvarId ⟨innerAlternatives⟩)) ∧
            innerReuseJoin.value =
              .jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩))
      · obtain ⟨innerValue, innerReuseValue⟩ := done
        rw [innerValue] at innerPre
        rw [innerReuseValue] at innerSteps
        cases innerPre
        cases innerSteps
        have block :=
          JumpStructuralEnvironment.countedCoveredResetHolderJoinRecursive (certified := certified)
            (executionContinuation := executionContinuation) (targetLocals := targetLocals)
            (rootAllocation := rootAllocation) (reserved := reserved) (rootMemory := rootMemory)
            (sourceJoins := sourceJoins) (sourceResult := sourceResult) (clightTail := clightTail)
            (headroom := headroom) (resultRelation :=
              FramedResultRelation reserved rootMemory returnType
                (CountedResultRelation program runtime primitives
                  ids.release.projection executionContinuation.callContinuation targetLocals
                  rootAllocation finalHeadroom))
            projection_eq certificate composites_eq includes decrementRefinement
            checkedProgramInput directTarget exclusive objectLayout namesNodup incrementHeader
            decrementHeader functionNames compatibility argumentsEnvironment header
            constructorIncludes setterIncludes objectSetHeader tagHeader setters littleEndian
            structural switch params typed declarationType discriminantType releasedFresh
            checkReleased checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget
            reuseParams flagType reference (by omega) fits consumedArgs consumedTypes slowReorder
            allocFresh keptPairs storedPositions fastReorder zFresh value reads nonempty
            positions readsFresh holderReorder innerSwitch innerParams innerTyped
            innerDeclarationType innerDiscriminantType innerReleasedFresh innerCheckReleased
            innerCheckFresh innerTokenFresh innerFlagFresh innerDistinct outerFresh innerValue
            innerReuseSwitch innerReuseTarget innerReuseParams innerFlagType innerReference
            innerFits innerConsumedArgs innerConsumedTypes innerSlowReorder innerAllocFresh
            innerKeptPairs innerStoredPositions innerFastReorder innerZFresh reuseFresh
            ownedAllocFresh restKept innerReuseValue
            (by
              intro bodyContinuation bodyCall _ _ _ _ bodyLowering
              have body :=
                ih (bounded := by omega) (executionContinuation := bodyContinuation)
                  (sourceJoins :=
                    (((sourceJoins.insert decl).insert innerDecl).insert innerReuseJoin).insert
                      reuseJoin)
                  (clightTail := bodyLowering.lowering.clightJoins)
                  (tailed := bodyLowering.lowering.clightJoins_eq_nil)
              unfold CountedReturnRecursive CountedLocatedRecursiveWith at body
              rw [bodyCall] at body
              exact body)
        intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts held
          sourceTyped rootExtension rootFrame execution
        exact block reservedValid rootAvoids rootBelow localsUnreserved located counts
          (entry _ held) sourceTyped rootExtension rootFrame execution
      have literalRefinement := literalRefinement done
      obtain ⟨basePrimitives, baseRuns, images, around⟩ := laws allowed
      have block :=
        LocatedRecursiveWith.withTrue_iff.mp
          (JumpStructuralEnvironment.countedCoveredResetHolderHeldJoinWith
            (extra := fun _ _ _ => True)
            (certified := certified) (frame := frame) (indices := indices)
            (executionContinuation := executionContinuation) (targetLocals := targetLocals)
            (rootAllocation := rootAllocation) (reserved := reserved) (rootMemory := rootMemory)
            (sourceJoins := sourceJoins) (sourceResult := sourceResult) (clightTail := clightTail)
            (headroom := headroom + cost) (resultRelation :=
              FramedResultRelation reserved rootMemory returnType
                (CountedResultRelation program runtime primitives
                  ids.release.projection executionContinuation.callContinuation targetLocals
                  rootAllocation finalHeadroom))
            projection_eq certificate composites_eq includes decrementRefinement
            checkedProgramInput directTarget exclusive objectLayout namesNodup incrementHeader
            decrementHeader functionNames compatibility argumentsEnvironment header
            constructorIncludes setterIncludes objectSetHeader tagHeader setters littleEndian
            structural switch params typed declarationType discriminantType releasedFresh
            checkReleased checkFresh tokenFresh flagFresh distinct value holderReorder
            innerSwitch innerParams innerTyped innerDeclarationType innerDiscriminantType
            innerReleasedFresh innerCheckReleased innerCheckFresh innerTokenFresh innerFlagFresh
            innerDistinct outerFresh innerPre literalRefinement (by omega) innerReuseSwitch
            innerReuseTarget innerReuseParams innerFlagType innerReference innerFits
            innerConsumedArgs innerConsumedTypes innerSlowReorder innerAllocFresh innerKeptPairs
            innerStoredPositions innerFastReorder innerZFresh reuseFresh ownedAllocFresh restKept
            (by unfold KeepsLetAssign; intros; trivial) (by unfold KeepsJump; intros; trivial)
            (by unfold KeepsIncrementZero; intros; trivial)
            (by unfold KeepsDecrement; intros; trivial) (by unfold KeepsRelease; intros; trivial)
            (by unfold KeepsPreserveTarget; intros; trivial)
            (fun {_} {_} next => by
              rw [projection_eq] at next ⊢
              exact LocatedRecursiveWith.withTrue_iff.mpr
                (LocatedEntryRelation.countedHolderFieldsReadsRecursive reads nonempty positions
                  certificate composites_eq functionNames compatibility
                  (fun declaration member {_} {_} holds => holds.writeFresh
                    (fun other inside => readsFresh declaration member other
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inside)))
                    (fun other inside => readsFresh declaration member other
                      (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ (List.mem_append_left _ inside))))
                    (readsFresh declaration member _ List.mem_cons_self)
                    (readsFresh declaration member _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                  (LocatedRecursiveWith.withTrue_iff.mp next)))
            (by
              intro bodyContinuation bodyCall _ _ _ _ bodyLowering
              exact CountedLocatedRecursiveWith.of_countedNil <|
                LocatedEntryRelation.countedResetHeldCountedRecursive (indices := indices)
                (size := sw.size) baseRuns images around argumentsEnvironment header
                literalRefinement includes decrementRefinement checkedProgramInput decrementHeader
                functionNames projection_eq incrementHeader directTarget certificate composites_eq
                compatibility setterIncludes setters littleEndian constructorIncludes
                objectSetHeader innerSteps (by omega)
                (LocatedEntryRelation.countedHeldReuseJoinCountedRecursive constructorIncludes
                  setterIncludes argumentsEnvironment objectSetHeader tagHeader setters
                  littleEndian compatibility header structural reuseSwitch reuseTarget reuseParams
                  flagType reference (by omega) fits consumedArgs consumedTypes slowReorder
                  allocFresh keptPairs storedPositions fastReorder zFresh
                  (fun {reuseContinuation} same => by
                    intro _ _ _ _ reuseLowering
                    have body :=
                      ih (bounded := by omega) (executionContinuation := reuseContinuation)
                        (sourceJoins :=
                          (((sourceJoins.insert decl).insert innerDecl).insert
                            innerReuseJoin).insert reuseJoin)
                        (clightTail := reuseLowering.lowering.clightJoins)
                        (tailed := reuseLowering.lowering.clightJoins_eq_nil)
                    unfold CountedReturnRecursive CountedLocatedRecursiveWith at body
                    rw [same.trans bodyCall] at body
                    intro valid avoids below unreserved _ _ _ _ _ located counts holds
                    exact body valid avoids below unreserved located counts holds.1))))
      intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts held
        sourceTyped rootExtension rootFrame execution
      exact block reservedValid rootAvoids rootBelow localsUnreserved located counts
        (entry _ held) sourceTyped rootExtension rootFrame execution
  | @resetReuseNestedChain headroom innerHeadroom fact allowed fuel decl next sw token flag owned
      indices reuseJoin typeName resultType alternatives rsw reuseFuel z consumed restOwned pairs
      lets innerBlock innerOrigin innerReleased holderPairs innerMasked innerOwned guarded
      heldLocals innerIndices count innerPre innerBodyJoins switch params typed declarationType
      discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct value
      reads nonempty positions readsFresh innerPreWrite innerPreErasure holderReorder inner
      literalRefinement reuseSwitch reuseTarget reuseParams flagType reference fits consumedArgs
      consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder zFresh entry _
      ih =>
      have headroomBelow := inner.bodyHeadroom_le
      have block :=
        LocatedRecursiveWith.withTrue_iff.mp
          (JumpStructuralEnvironment.countedCoveredResetHolderNestedJoinWith
            (extra := fun _ _ _ => True)
            (bodyExtra := fun _ _ _ => True)
            (certified := certified) (frame := frame) (indices := indices)
            (executionContinuation := executionContinuation) (targetLocals := targetLocals)
            (rootAllocation := rootAllocation) (reserved := reserved) (rootMemory := rootMemory)
            (sourceJoins := sourceJoins) (sourceResult := sourceResult) (clightTail := clightTail)
            (innerHeadroom := innerHeadroom) (resultRelation :=
              FramedResultRelation reserved rootMemory returnType
                (CountedResultRelation program runtime primitives
                  ids.release.projection executionContinuation.callContinuation targetLocals
                  rootAllocation finalHeadroom))
            (pre := fun state => HolderFields innerOrigin count state ∧ innerPre state)
            (preGuarded := sw.masked ++ owned)
            projection_eq certificate composites_eq includes decrementRefinement
            checkedProgramInput directTarget exclusive objectLayout namesNodup incrementHeader
            decrementHeader functionNames compatibility argumentsEnvironment header structural
            switch params typed declarationType discriminantType releasedFresh checkReleased
            checkFresh tokenFresh flagFresh distinct value holderReorder (fun _ member => member)
            (fun holds fresh =>
              ⟨holds.1.write (fresh _ (holderReorder.mem_iff.mpr List.mem_cons_self)),
                innerPreWrite holds.2 fresh⟩)
            (fun holds erasure => ⟨holds.1.of_countErasure erasure, innerPreErasure holds.2 erasure⟩)
            (by unfold KeepsLetAssign; intros; trivial) (by unfold KeepsJump; intros; trivial)
            (by unfold KeepsIncrementZero; intros; trivial)
            (by unfold KeepsDecrement; intros; trivial) (by unfold KeepsRelease; intros; trivial)
            (by unfold KeepsPreserveTarget; intros; trivial)
            (fun {_} {_} next => LocatedRecursiveWith.withTrue_iff.mpr
              (LocatedEntryRelation.countedHolderFieldsReadsGuarded reads nonempty positions
                projection_eq certificate composites_eq functionNames compatibility readsFresh
                (fun declaration member {_} {_} holds => innerPreWrite holds fun other inside =>
                  readsFresh declaration member other
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inside)))
                (fun holds fresh => holds.writeFresh
                  (fun other inside => fresh other
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inside)))
                  (fun other inside => fresh other
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ inside))))
                  (fresh _ List.mem_cons_self) (fresh _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                (LocatedRecursiveWith.withTrue_iff.mp next)))
            (fun {_ _} => NestedResetSimulationWith.true_iff.mpr (NestedResetReady.simulation
              projection_eq certificate composites_eq includes decrementRefinement
              checkedProgramInput directTarget exclusive objectLayout namesNodup incrementHeader
              decrementHeader functionNames compatibility argumentsEnvironment header structural
              constructorIncludes setterIncludes objectSetHeader tagHeader setters littleEndian
              literalRefinement inner (by omega) (sourceJoins := sourceJoins.insert decl)
              (frame := frame) (cells := []) (fun _ member => absurd member List.not_mem_nil)
              (keep := fun _ => True) (fun _ _ => trivial) (fun _ _ _ => trivial)
              (fun _ _ => trivial) (fun _ _ => trivial)))
            (by
              intro bodyContinuation bodyCall _ _ _ _ bodyLowering
              refine LocatedRecursiveWith.withTrue_iff.mpr ?_
              exact LocatedEntryRelation.countedHeldReuseJoinCountedRecursive constructorIncludes
                setterIncludes argumentsEnvironment objectSetHeader tagHeader setters
                littleEndian compatibility header structural reuseSwitch reuseTarget reuseParams
                flagType reference (by omega) fits consumedArgs consumedTypes slowReorder
                allocFresh keptPairs storedPositions fastReorder zFresh
                (fun {reuseContinuation} same => by
                  intro _ _ _ _ reuseLowering
                  have body :=
                    ih (bounded := by omega) (executionContinuation := reuseContinuation)
                      (sourceJoins := (innerBodyJoins (sourceJoins.insert decl)).insert reuseJoin)
                      (clightTail := reuseLowering.lowering.clightJoins)
                      (tailed := reuseLowering.lowering.clightJoins_eq_nil)
                  unfold CountedReturnRecursive CountedLocatedRecursiveWith at body
                  rw [same.trans bodyCall] at body
                  intro valid avoids below unreserved _ _ _ _ _ located counts holds
                  exact body valid avoids below unreserved located counts holds.1)))
      intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts held
        sourceTyped rootExtension rootFrame execution
      exact block reservedValid rootAvoids rootBelow localsUnreserved located counts
        (entry _ held) sourceTyped rootExtension rootFrame execution

/-- The field positions of a reset object of constructor shape: when `x` holds the address of an
object of the shape `constructor layouts` whose header tag is the tag of the constructor `info`,
and `info` has the only layout of `layouts` with that tag, pairs whose positions are, up to order,
those of the `info.size` object fields give `ResetPositions x pairs [] []`
(`ResetPositions.of_layout`), for every local, layouts, constructor, pairs and state. -/
theorem ResetPositions.of_shape {x : FVarId} {pairs : List (FVarId × Nat)}
    {state : CertiLean.Runtime.State} {cell : CertiLean.Runtime.Address}
    {layouts : List ConstructorLayout} {info : CtorInfo}
    (read : state.read x = some (.heap cell))
    (holds : ObjectShape.Holds state.heap (.constructor layouts) (.heap cell))
    (tag : ∀ object, state.heap cell = some object → object.header.tag = info.cidx)
    (unique : ∀ layout ∈ layouts, layout.tag = info.cidx → layout = .ofInfo info)
    (positions : (pairs.map Prod.snd).Perm (List.range info.size)) :
    ResetPositions x pairs [] [] state := by
  cases holds with
  | constructorHeap _ _ object lookup layout member matched =>
      have same := unique layout member (matched.1.symm.trans (tag object lookup))
      subst same
      exact ResetPositions.of_layout read lookup matched positions

/-- **A field read keeps the entry fact of a reset block.** At the covered fact of `x :: owned`,
the positions `ResetPositions x ((pending, index) :: released) masked indices` and no unboxed scalar
in an object local of `masked ++ owned`, reading the field at `index` of the object of `x` into a
local `y` whose name no local of `masked ++ x :: owned` has gives the same three facts with `y` at
the head of the masked locals and `index` at the head of their indices
(`ResetPositions.write_projection`), for every frame, locals, pairs, indices and state: the field
is no scalar since the fields of every constructor cell are present (`ChildrenPresent`). These are
the facts that `CoveredJoinsReadyWith.resetReuse` enters with, so the premise `factWrite` of
`CoveredJoinsReadyWith.projection` holds for each field read before the block. -/
theorem ResetPositions.write_entry {frame : List CertiLean.Runtime.Value}
    {x y pending : FVarId} {owned masked : List FVarId} {released : List (FVarId × Nat)}
    {indices : List Nat} {index : Nat} {state : CertiLean.Runtime.State}
    {object result : CertiLean.Runtime.Value}
    (holds : CoveredFact frame (x :: owned) state ∧
      ResetPositions x ((pending, index) :: released) masked indices state ∧
      ObjectLocalsBoxed directContext (masked ++ owned) state)
    (fresh : ∀ other ∈ masked ++ x :: owned, other.name ≠ y.name)
    (read : state.read x = some object)
    (projection : CertiLean.Runtime.ObjectProjection index object state state result) :
    CoveredFact frame (x :: owned) (state.write y result) ∧
      ResetPositions x released (y :: masked) (index :: indices) (state.write y result) ∧
      ObjectLocalsBoxed directContext ((y :: masked) ++ owned) (state.write y result) := by
  obtain ⟨covered, positions, boxed⟩ := holds
  have present : CertiLean.Source.Ownership.Invariant.PresentValue state result := by
    rcases projection with ⟨lookup, payload, field⟩
    obtain ⟨children, synchronous, childrenPresent⟩ := covered.2.1 _ _ lookup
    rw [payload] at synchronous
    simp only [CertiLean.Runtime.Payload.synchronousChildren?, Option.some.injEq] at synchronous
    subst synchronous
    exact childrenPresent _ (List.mem_of_getElem? field)
  refine ⟨⟨covered.1.write fun other member => fresh other (List.mem_append.mpr (.inr member)),
      covered.2.1.write _ _, covered.2.2.write _ _⟩,
    positions.write_projection (fresh x (List.mem_append.mpr (.inr List.mem_cons_self)))
      (fun other member => fresh other (List.mem_append.mpr (.inl member))) read projection,
    boxed.write fun isScalar _ => ?_⟩
  subst isScalar
  exact (show False from present).elim

/-- In a state in which the constructor arm of `info` of a `cases` on `x` is selected
(`AltSelected`), every object at the heap address that `x` holds has the tag `info.cidx`. For every
runtime, local, constructor, arm and state. -/
theorem AltSelected.heapTag {x : FVarId} {info : CtorInfo} {code : Code .impure}
    {state : CertiLean.Runtime.State} {cell : CertiLean.Runtime.Address}
    (selected : AltSelected primitives x (.ctorAlt info code) state)
    (read : state.read x = some (.heap cell)) :
    ∀ object, state.heap cell = some object → object.header.tag = info.cidx := by
  obtain ⟨value, valueRead, tag⟩ := selected
  rw [read] at valueRead
  cases valueRead
  intro object lookup
  simpa [CertiLean.Runtime.Value.caseTag?, lookup] using
    (CertiLean.Runtime.Value.caseTag?_of_readTag? tag)

/-- In a state in which the constructor arm of `info` of a `cases` on `x` is selected, every layout
of `layouts` that matches the object of `x` has the `info.size` object fields of `info`, when
`info` has the only layout of `layouts` with its tag (`AltSelected.heapTag`). This is the premise
`sized` of `ResetPositions.write_first` for every shape `constructor layouts`. -/
theorem AltSelected.layoutFields {x : FVarId} {info : CtorInfo} {code : Code .impure}
    {state : CertiLean.Runtime.State} {layouts : List ConstructorLayout}
    (selected : AltSelected primitives x (.ctorAlt info code) state)
    (unique : ∀ layout ∈ layouts, layout.tag = info.cidx → layout = .ofInfo info) :
    ∀ cell object, state.read x = some (.heap cell) → state.heap cell = some object →
      ∀ layout ∈ layouts, layout.Matches object → layout.objectFields = info.size := by
  intro cell object read lookup layout member matched
  have same := unique layout member (matched.1.symm.trans (selected.heapTag read object lookup))
  subst same
  rfl

/-- `uniqueLayoutTag info layouts`: every layout of `layouts` with the tag `info.cidx` is the layout
of `info` (`ConstructorLayout.ofInfo`), as a Boolean test. -/
def uniqueLayoutTag (info : CtorInfo) (layouts : List ConstructorLayout) : Bool :=
  layouts.all fun layout => layout.tag != info.cidx || layout == .ofInfo info

/-- A `uniqueLayoutTag` test that holds gives the premise `unique` of
`AltSelected.layoutFields`, for every constructor and layout list. -/
theorem uniqueLayoutTag_sound {info : CtorInfo} {layouts : List ConstructorLayout}
    (checked : uniqueLayoutTag info layouts = true) :
    ∀ layout ∈ layouts, layout.tag = info.cidx → layout = .ofInfo info := by
  intro layout member tag
  have test := List.all_eq_true.mp checked layout member
  simpa [tag] using test

/-- The layout list of one constructor passes `uniqueLayoutTag`, for every constructor. -/
example (info : CtorInfo) : uniqueLayoutTag info [.ofInfo info] = true := by
  simp [uniqueLayoutTag]

/-- **The first field read of a reset object.** At the covered fact of `x :: owned` with no
unboxed scalar in an object local of `owned`, when every object address that `x` may hold has the
shape `constructor layouts` (`shape`) and every layout of `layouts` that matches the object of `x`
has `count` object fields (`sized`), reading the field at `index` of the object of `x` into a
local `y` whose name no local of `x :: owned` has gives the entry fact of a reset block with the
one masked local `y` at `index` and the pairs `pairs`, when the positions of
`(pending, index) :: pairs` are, up to order, those of the `count` fields
(`ResetPositions.of_layout`, then `ResetPositions.write_entry`). For every frame, locals, layouts,
pairs and state. `sized` holds when the layouts agree on their field count, or by the tag of the
selected arm of a `cases` on `x` (`AltSelected.layoutFields`). -/
theorem ResetPositions.write_first {frame : List CertiLean.Runtime.Value}
    {x y pending : FVarId} {owned : List FVarId} {pairs : List (FVarId × Nat)} {index count : Nat}
    {layouts : List ConstructorLayout} {state : CertiLean.Runtime.State}
    {object result : CertiLean.Runtime.Value}
    (covered : CoveredFact frame (x :: owned) state)
    (boxed : ObjectLocalsBoxed directContext owned state)
    (shape : ∀ cell, state.read x = some (.heap cell) →
      ObjectShape.Holds state.heap (.constructor layouts) (.heap cell))
    (sized : ∀ cell object, state.read x = some (.heap cell) → state.heap cell = some object →
      ∀ layout ∈ layouts, layout.Matches object → layout.objectFields = count)
    (positions : (((pending, index) :: pairs).map Prod.snd).Perm (List.range count))
    (fresh : ∀ other ∈ x :: owned, other.name ≠ y.name)
    (read : state.read x = some object)
    (projection : CertiLean.Runtime.ObjectProjection index object state state result) :
    CoveredFact frame (x :: owned) (state.write y result) ∧
      ResetPositions x pairs [y] [index] (state.write y result) ∧
      ObjectLocalsBoxed directContext ([y] ++ owned) (state.write y result) := by
  have start : ResetPositions x ((pending, index) :: pairs) [] [] state := by
    rcases projection with ⟨_, _, _⟩
    cases shape _ read with
    | constructorHeap _ _ cellObject lookup layout member matched =>
        rw [← sized _ cellObject read lookup layout member matched] at positions
        exact ResetPositions.of_layout read lookup matched positions
  exact ResetPositions.write_entry ⟨covered, start, boxed⟩ fresh read projection

/-- A field read `let y := x.index` of the reset object `x` before a body that is ready at the
entry fact of a reset block with `y` at the head of the masked locals is ready at the entry fact
with the pair `(pending, index)` not yet read: the constructor `projection`, whose premise
`factWrite` is `ResetPositions.write_entry`, for every flag, frame, locals, pairs, indices and
body. -/
theorem CoveredJoinsReady.resetProjection {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat} {resetCalls : Bool}
    {declaration : LetDecl .impure} {next : Code .impure} {x pending : FVarId}
    {owned masked : List FVarId} {released : List (FVarId × Nat)} {indices : List Nat}
    {index : Nat}
    (valueShape : declaration.value = .oproj index x)
    (objectType : Direct.isObjectType declaration.type = true)
    (fresh : ∀ other ∈ masked ++ x :: owned, other.name ≠ declaration.fvarId.name)
    (nextReady :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom
        (fun state => CoveredFact frame (x :: owned) state ∧
          ResetPositions x released (declaration.fvarId :: masked) (index :: indices) state ∧
          ObjectLocalsBoxed directContext ((declaration.fvarId :: masked) ++ owned) state)
        next) :
    CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom resetCalls headroom
      (fun state => CoveredFact frame (x :: owned) state ∧
        ResetPositions x ((pending, index) :: released) masked indices state ∧
        ObjectLocalsBoxed directContext (masked ++ owned) state)
      (.let declaration next) :=
  .projection valueShape objectType
    (fun held read projection => ResetPositions.write_entry held fresh read projection) nextReady

/-- The first field read `let y := x.index` of the reset object `x`, before a body that is ready
at the entry fact of a reset block with the one masked local `y`, is ready at the covered fact of
`x :: owned`, no unboxed scalar in an object local of `owned` and the shape `constructor layouts`
of every value of `x`, in the states of `selected` (such as those in which a `cases` arm is
selected, `AltSelected`), when in those states the layouts that match the object of `x` have
`count` object fields and the positions of `(pending, index) :: pairs` are those of the `count`
fields: the constructor `projection`, whose premise `factWrite` is `ResetPositions.write_first`,
for every flag, frame, locals, layouts, states and body. -/
theorem CoveredJoinsReady.firstResetProjection {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat} {resetCalls : Bool}
    {declaration : LetDecl .impure} {next : Code .impure} {x pending : FVarId}
    {owned : List FVarId} {pairs : List (FVarId × Nat)} {index count : Nat}
    {layouts : List ConstructorLayout} {selected : CertiLean.Runtime.State → Prop}
    (valueShape : declaration.value = .oproj index x)
    (objectType : Direct.isObjectType declaration.type = true)
    (sized : ∀ state, selected state → ∀ cell object, state.read x = some (.heap cell) →
      state.heap cell = some object → ∀ layout ∈ layouts, layout.Matches object →
        layout.objectFields = count)
    (positions : (((pending, index) :: pairs).map Prod.snd).Perm (List.range count))
    (fresh : ∀ other ∈ x :: owned, other.name ≠ declaration.fvarId.name)
    (nextReady :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom
        (fun state => CoveredFact frame (x :: owned) state ∧
          ResetPositions x pairs [declaration.fvarId] [index] state ∧
          ObjectLocalsBoxed directContext ([declaration.fvarId] ++ owned) state)
        next) :
    CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom resetCalls headroom
      (fun state => (CoveredFact frame (x :: owned) state ∧
        ObjectLocalsBoxed directContext owned state ∧
        ∀ value, state.read x = some value →
          ObjectShape.Holds state.heap (.constructor layouts) value) ∧ selected state)
      (.let declaration next) :=
  .projection valueShape objectType
    (fun held read projection =>
      ResetPositions.write_first held.1.1 held.1.2.1 (fun cell => held.1.2.2 (.heap cell))
        (sized _ held.2) positions fresh read projection)
    nextReady

/-- A `return x` of an owned local `x` that is ready to return is `CoveredJoinsReady` at the
covered fact of `[x]`, for every frame and final headroom: an instance of the constructor `cases`,
whose premise `joinPoints` holds since a return emits no join point. -/
example {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom : Nat} {x : FVarId}
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType x) :
    CoveredJoinsReady certified program runtime projectionIds primitives directContext returnType
        caller signatures frame finalHeadroom finalHeadroom
        (fun state => CoveredFact frame [x] state ∧ True) (.return x) :=
  .cases (extra := fun _ => True)
    (.covered (.return x ready (Nat.le_refl _) (List.mem_singleton_self x)))
    (by simp only [Direct.emitJoinPoints]; rfl) fun _ held => held

/-- An object `cases` on `x` with one constructor arm of `info` whose body starts with the first
field read of `x` before a reset block is `CoveredJoinsReady` at the covered fact of `x :: owned`,
no unboxed scalar in an object local of `owned` and the shape `constructor layouts` of every value
of `x`, when `uniqueLayoutTag info layouts` holds: the constructor `objectCases` (a `cases` with one
arm is emitted as a `switch`), whose discriminant is an object-tag discriminant by the shape
(`ObjectShape.Holds.objectTagDiscriminant`) and whose arm is `firstResetProjection` at the selected
arm (`AltSelected.layoutFields`), for every frame, locals, layouts and body. -/
example {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat} {typeName : Name}
    {resultType discriminantType : Expr} {x pending : FVarId} {owned : List FVarId}
    {pairs : List (FVarId × Nat)} {index : Nat} {layouts : List ConstructorLayout}
    {info : CtorInfo} {declaration : LetDecl .impure} {next : Code .impure}
    (discriminantLookup : directContext.localType x = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    (valueShape : declaration.value = .oproj index x)
    (fieldType : Direct.isObjectType declaration.type = true)
    (unique : uniqueLayoutTag info layouts = true)
    (positions : (((pending, index) :: pairs).map Prod.snd).Perm (List.range info.size))
    (fresh : ∀ other ∈ x :: owned, other.name ≠ declaration.fvarId.name)
    (nextReady :
      CoveredJoinsReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom
        (fun state => CoveredFact frame (x :: owned) state ∧
          ResetPositions x pairs [declaration.fvarId] [index] state ∧
          ObjectLocalsBoxed directContext ([declaration.fvarId] ++ owned) state)
        next) :
    CoveredJoinsReady certified program runtime projectionIds primitives directContext returnType
      caller signatures frame finalHeadroom headroom
      (fun state => CoveredFact frame (x :: owned) state ∧
        ObjectLocalsBoxed directContext owned state ∧
        ∀ value, state.read x = some value →
          ObjectShape.Holds state.heap (.constructor layouts) value)
      (.cases (.mk typeName resultType x ⟨[.ctorAlt info (.let declaration next)]⟩)) :=
  .objectCases discriminantLookup objectType
    (fun _ _ held read => (held.2.2 _ read).objectTagDiscriminant) (fun _ => rfl)
    fun alternative member => by
    rcases List.mem_singleton.mp member with rfl
    exact CoveredJoinsReady.firstResetProjection valueShape fieldType
      (fun _ selected => selected.layoutFields (uniqueLayoutTag_sound unique)) positions fresh
      nextReady

end CertiLean.CompCert.V318.Concrete.Runtime

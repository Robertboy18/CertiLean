/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.CoveredKeeping
import CertiLean.Simulation.Concrete.Heap.CoveredPersistent
import CertiLean.Simulation.Concrete.Heap.CoveredRead
import CertiLean.Simulation.Concrete.Heap.CoveredReadCall

/-!
# Owned reads of persistent statics and cells

A ground read `let x := g` of an ordinary constant `g` (`x = l_g;`) and a once read `let x := c`
of a closed term `c` read a value that the module initializer marked persistent (`m_rc = 0`).
`CoveredReadReady` (`Heap/CoveredRead.lean`) keeps the read local borrowed; when the read value is
persistent in the state, the local can instead join the owned locals of the covered fact, once per
use (`CoveredFact.write_persistentShared`), so the covered body after it may pass it to calls at
any position, store it in constructor fields or return it.

* `CountedLocatedRecursiveWith.of_imp`: a counted simulation at a fact is one at every stronger
  fact.
* `PersistentReadReady … pointers cells headroom owned code`: `code` is a body of
  `CoveredReadReady` after a run of ground reads of the entries of `pointers` and once reads of the
  entries of `cells`, each of which adds its local to the owned locals, of object projections
  `let y := x.i`, whose local stays borrowed, of unboxed scalar literals and `Nat` literals
  below `UInt32.size`, whose locals are owned, and of the nodes of a covered body that move no
  read: boxed scalars, increments, constructors with runtime fields, stores of scalar data and
  calls of counted declarations (the premises of the constructors of `CoveredRunReady` of the
  same names).
* `PersistentReadReady.countedReturnRecursiveOf`: its counted simulation at the covered fact
  together with a fact that every step of a covered body keeps (`CoveredKeeps`) and under which
  the values of the tables are persistent, when every body of `CoveredReadReady` has it and the
  calls of the names of the signatures run from the source states where the fact holds.

The counted call of a generated function whose body is `PersistentReadReady` is
`PersistentReadReady.countedClightCallReturnAboveWith` (`Heap/CoveredReadKeeping.lean`).

These hold for every program, function, table of statics and cells and covered body.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}

/-- A counted simulation of `code` at `fact` is one at every stronger fact `stronger`. -/
theorem CountedLocatedRecursiveWith.of_imp {headroom : Nat}
    {fact stronger : CertiLean.Runtime.State → Prop} {code : Code .impure}
    (implies : ∀ state, stronger state → fact state)
    (recursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom fact code) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom stronger code := by
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  exact recursive valid avoids below unreserved located counts (implies _ holds)

/--
`PersistentReadReady … returnType caller signatures frame finalHeadroom pointers cells headroom
owned code`: `code` is a body of `CoveredReadReady` after a run of ground reads `let x := g` of
entries `(g, identifier)` of `pointers` and once reads `let x := c` of entries of `cells` (with the
premises of `CoveredReadReady.groundRead` and `CoveredReadReady.onceRead`), each a `let` whose
local no owned local names and which joins the owned locals of the rest (any number of times),
of projections `let y := x.i` with an object type between them (the premises of
`CoveredRunReady.projection`), whose local stays borrowed, of unboxed scalar literals
`let x := l` (the premises of `CoveredRunReady.scalarLiteral`) and of `Nat` literals below
`UInt32.size` with an object type (the premises of `CoveredRunReady.natural`), whose locals are
owned, and of the nodes `boxedScalar`, `inc`, `persistentInc`, `reference`, `scalarSet`,
`usizeSet` and `call` of a covered body (the premises of the constructors of `CoveredRunReady` of
the same names), after which the reads go on.
-/
inductive PersistentReadReady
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
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    Nat → List FVarId → Code .impure → Prop where
  /-- A body of `CoveredReadReady`. -/
  | covered {headroom : Nat} {owned : List FVarId} {code : Code .impure}
      (ready :
        CoveredReadReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom pointers cells headroom owned code) :
      PersistentReadReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom pointers cells headroom owned code
  /-- The ground read `let x := g` of an entry `(g, identifier)` of `pointers`, whose local `x`
  is owned in the rest, `copies + 1` times (its value is persistent,
  `OwnedLocalsCovered.sharePersistent`). -/
  | groundRead {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {name : Name} {info : Direct.FunctionInfo}
      {identifier : Clight.Ident} {copies : Nat}
      (member : (name, identifier) ∈ pointers)
      (valueShape : declaration.value = .fap name #[])
      (objectType : Direct.isObjectType declaration.type = true)
      (notCurrent : (directContext.currentFunction == name) = false)
      (infoRequired : Direct.requireFunction directContext name = .ok info)
      (callMode : info.callMode = .ordinary)
      (referenceMode : info.referenceMode ≠ .closedTerm)
      (parameters : info.signature.params = #[])
      (signatureObject : Direct.isObjectType info.signature.type = true)
      (identifierResolution : LP64ClightContext.context.identifier info.cName = some identifier)
      (notLocal : identifier ∉ (caller.parameters ++ caller.variables).map Prod.fst)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        PersistentReadReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom pointers cells headroom
          (List.replicate copies declaration.fvarId ++ declaration.fvarId :: owned) next) :
      PersistentReadReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom pointers cells headroom owned
        (.let declaration next)

  /-- The once read `let x := c` of an entry `(c, type, slot, cell)` of `cells`, whose local `x` is
  owned in the rest, `copies + 1` times (its value is persistent,
  `OwnedLocalsCovered.sharePersistent`). -/
  | onceRead {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {name : Name} {info : Direct.FunctionInfo} {onceName : String}
      {surface : Surface.CType} {valueType : Clight.CType} {ids : OnceHeaderClight.Identifiers}
      {slot cell init : Clight.Ident} {copies : Nat}
      (member : (name, declaration.type, slot, cell) ∈ cells)
      (valueShape : declaration.value = .fap name #[])
      (surfaceEmission : Direct.ofImpureType declaration.type = .ok surface)
      (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
      (readName : Direct.closedTermReadName declaration.type = some onceName)
      (notCurrent : (directContext.currentFunction == name) = false)
      (infoRequired : Direct.requireFunction directContext name = .ok info)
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
          identifier ∉ (caller.parameters ++ caller.variables).map Prod.fst)
      (onceMember :
        (ids.once, .function (.internal (OnceHeaderClight.clight1TypedFunction ids valueType))) ∈
          program.input.definitions)
      (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
      (stateOffset :
        FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
          some (Offset.zero, .full))
      (initDefined : init ∈ program.input.definitions.map Prod.fst)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        PersistentReadReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom pointers cells headroom
          (List.replicate copies declaration.fvarId ++ declaration.fvarId :: owned) next) :
      PersistentReadReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom pointers cells headroom owned
        (.let declaration next)
  /-- The projection `let y := x.i` (`oproj`) with an object result type between the reads, where
  no owned local has the name of `y`: `y` is borrowed, and the owned locals of the rest are those of
  the `let`. -/
  | projection {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {index : Nat} {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = GeneratedMain.Clight1Execution.Layout.composites)
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        PersistentReadReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom pointers cells headroom owned next) :
      PersistentReadReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom pointers cells headroom owned
        (.let declaration next)
  /-- The unboxed scalar literal `let x := l` (`uint8` to `usize`) between the reads, with the
  premises of `CoveredRunReady.scalarLiteral`: `x` is an owned local of the rest, and its value
  owns no reference. -/
  | scalarLiteral {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {literal : LitValue} {functionDeclaration : Decl .impure}
      (directContext_eq :
        directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params
        })
      (literalRefinement :
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit literal)
      (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (localScalar : ScalarLocal directContext declaration.fvarId)
      (nextReady :
        PersistentReadReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom pointers cells headroom
          (declaration.fvarId :: owned) next) :
      PersistentReadReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom pointers cells headroom owned
        (.let declaration next)
  /-- The `Nat` literal `let x := n` below `UInt32.size` with an object type between the reads
  (the C code calls `lean_unsigned_to_nat`), with the premises of `CoveredRunReady.natural` and
  the input of the checked program: `x` is an owned local of the rest, and its value, a tagged
  scalar, owns no reference. -/
  | natural {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {literal : Nat} {functionDeclaration : Decl .impure}
      (checkedProgramInput : program.input = certified.program)
      (directContext_eq :
        directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params
        })
      (literalHeader :
        Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
      (literalRefinement :
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit (.nat literal))
      (range : literal < UInt32.size)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        PersistentReadReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom pointers cells headroom
          (declaration.fvarId :: owned) next) :
      PersistentReadReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom pointers cells headroom owned
        (.let declaration next)
  /-- The boxed scalar `let y := v` between the reads, with the premises of
  `CoveredRunReady.boxedScalar`: `y` is an owned local of the rest, `copies + 1` times. -/
  | boxedScalar {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {index : Nat} {functionDeclaration : Decl .impure} {copies : Nat}
      (directContext_eq :
        directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params
        })
      (boxHeader :
        Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (literalRefinement :
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : Clight1.BoxedScalarValue index declaration.value)
      (fit : index < 2 ^ 31)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        PersistentReadReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom pointers cells headroom
          (List.replicate copies declaration.fvarId ++ declaration.fvarId :: owned) next) :
      PersistentReadReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom pointers cells headroom owned
        (.let declaration next)
  /-- `inc x n c false` with `n ≤ LEAN_RC_INC_MAX` between the reads, with the premises of
  `CoveredRunReady.inc`: `x` gains `n` owned copies. -/
  | inc {headroom : Nat} {owned : List FVarId} {objectId : FVarId} {count : Nat}
      {check : Bool} {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (header :
        OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (small : count ≤ 0x10000)
      (nextReady :
        PersistentReadReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom pointers cells headroom
          (List.replicate count objectId ++ owned) next) :
      PersistentReadReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom pointers cells (headroom + count) owned
        (.inc objectId count check false next)
  /-- A persistent `inc` between the reads, which keeps the state. -/
  | persistentInc {headroom : Nat} {owned : List FVarId} {objectId : FVarId} {count : Nat}
      {check : Bool} {next : Code .impure}
      (nextReady :
        PersistentReadReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom pointers cells headroom owned next) :
      PersistentReadReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom pointers cells headroom owned
        (.inc objectId count check true next)
  /-- The constructor `let y := ctor info xs` with a runtime field between the reads, with the
  premises of `CoveredRunReady.reference`: the values of the owned locals `consumed` of the
  arguments move into the new object, and `y` replaces them among the owned locals. -/
  | reference {headroom : Nat} {owned consumed kept : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {info : CtorInfo} {arguments : Array (Arg .impure)}
      {functionDeclaration : Decl .impure}
      (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
      (directContext_eq :
        directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params
        })
      (setterHeader :
        Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (valueShape : declaration.value = .ctor info arguments)
      (arguments_eq : arguments.toList = consumed.map fun id => (.fvar id : Arg .impure))
      (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
      (objectTypes :
        ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
          Direct.isObjectType type = true)
      (reorder : owned.Perm (consumed ++ kept))
      (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
      (nextReady :
        PersistentReadReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom pointers cells headroom
          (declaration.fvarId :: kept) next) :
      PersistentReadReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom pointers cells headroom owned
        (.let declaration next)
  /-- The store `sset x[i, offset] : type := v` between the reads, with the premises of
  `CoveredRunReady.scalarSet`: the owned locals stay. Nothing here excludes a store into the
  object of a value of the tables, nor a later read of that static or cell, which then reads the
  stored field: `State.Persistent` asks that the object at the address of the value be uncounted
  (its count), not that its contents stay, and a store keeps the count. The bound on such stores
  is the writable memory of the target: the counted simulation of a store asks that the count
  word and the scalar area of the stored object be writable (`CountsReady`,
  `AllocationStateRelation.scalarAreaWritable`), which an object in read-only memory is not. -/
  | scalarSet {headroom : Nat} {owned : List FVarId} {objectId valueId : FVarId}
      {wordIndex offset : Nat} {type : Expr} {next : Code .impure}
      {functionDeclaration : Decl .impure}
      (includes : ScalarSetRuntimeLayer.Includes runtime program)
      (directContext_eq :
        directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params
        })
      (setters : ScalarSetters program runtimeHeader)
      (littleEndian : primitives.byteOrder = .little)
      (offsetFit : 8 * wordIndex + offset < UInt32.size)
      (aligned :
        Int.ofNat (8 + 8 * wordIndex + offset) % ScalarSetRuntimeLayer.storeAlignment type = 0)
      (nextReady :
        PersistentReadReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom pointers cells headroom owned next) :
      PersistentReadReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom pointers cells headroom owned
        (.sset objectId wordIndex offset valueId type next)
  /-- The store `uset x[i] := v` between the reads, with the premises of
  `CoveredRunReady.usizeSet`: the owned locals stay. As for `scalarSet`, nothing here excludes a
  store into the object of a value of the tables or a later read of it: the persistence of the
  value is the uncounted count of its object, which the store keeps, and the stored object must
  be writable target memory. -/
  | usizeSet {headroom : Nat} {owned : List FVarId} {objectId valueId : FVarId} {index : Nat}
      {next : Code .impure} {functionDeclaration : Decl .impure}
      (includes : ScalarSetRuntimeLayer.Includes runtime program)
      (directContext_eq :
        directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params
        })
      (setters : ScalarSetters program runtimeHeader)
      (indexFit : index < UInt32.size)
      (nextReady :
        PersistentReadReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom pointers cells headroom owned next) :
      PersistentReadReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom pointers cells headroom owned
        (.uset objectId index valueId next)
  /-- The call `let y := f ids` of a counted declaration `f` of `signatures` between the reads,
  with the premises of `CoveredRunReady.call`: the owned locals `consumed` of the owned positions
  move into the call, and `y` and the others, `kept`, are the owned locals of the rest. -/
  | call {headroom : Nat} {owned consumed kept : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {signature : CountedSignature certified program runtime}
      {ids : List FVarId}
      (callLet :
        CallLet program directContext caller (CountedSignature.functions signatures) declaration)
      (notTail : Direct.isTailCall directContext (.let declaration next) = false)
      (signature_eq : signatures callLet.name = some signature)
      (arguments_eq : callLet.arguments.toList = ids.map fun id => (.fvar id : Arg .impure))
      (parameterTypes :
        CallParameterTypes directContext callLet.arguments.toList
          signature.callee.declaration.params.toList)
      (resultTyped :
        ∀ result, GeneratedValueType result signature.callee.declaration.type →
          GeneratedValueType result declaration.type)
      (consumed_eq :
        CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow)) ids = consumed)
      (ownedIds : ∀ id ∈ ids, id ∈ owned)
      (reorder : owned.Perm (consumed ++ kept))
      (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
      (resultBoxed :
        Direct.isObjectType signature.callee.declaration.type = false →
          ScalarLocal directContext declaration.fvarId)
      (nextReady :
        PersistentReadReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom pointers cells headroom
          (declaration.fvarId :: kept) next) :
      PersistentReadReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom pointers cells
        (headroom + signature.cost) owned (.let declaration next)

/-- **Soundness of `PersistentReadReady` from its covered bodies.** For a fact `keeps` of the source
state that every step of a covered body keeps (`keeping`) and under which every value of the tables
`pointers` and `cells` is persistent (`persists`), when every body of `CoveredReadReady` at every
headroom with room for the count 1 has the counted simulation from that headroom to
`finalHeadroom` at the covered fact together with `keeps` (`coveredRecursive`), so does every body
of `PersistentReadReady` at `headroom` with room `bounded`, for every program of `certified`, under
the premises of the reads of `CoveredReadReady.countedReturnRecursiveAbove` and, for the nodes
between the reads, the input `checkedProgramInput` and target `directTarget` of the program, its
function names `functionNames` and literal compatibility `compatibility`, and, for the calls
between the reads, calls of the names of `signatures` that run from the source states where
`keeps` holds (`runs`) from the caller worlds of `above` (`aboveAt`). An owned read of a
static or of a cell moves the covered fact by `CoveredFact.write_persistentShared`; a projection
writes a borrowed local and a scalar or `Nat` literal an owned local whose value is no heap
reference (`scalarLiteralLet_unheaped`, `naturalLet_unheaped`); the nodes of a covered body are
the node rules of `CoveredRunReady.countedReturnRecursiveAboveWith`, a call
`LocatedEntryRelation.coveredCallLetRecursiveAboveWith`. -/
theorem PersistentReadReady.countedReturnRecursiveOf {keeps : CertiLean.Runtime.State → Prop}
    (keeping : CoveredKeeps primitives keeps)
    {returnType : Expr} {finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {staticValue value : Name → SourceValue}
    (persists :
      ∀ {state : CertiLean.Runtime.State}, keeps state →
        (∀ entry ∈ pointers, state.Persistent (staticValue entry.1)) ∧
          ∀ entry ∈ cells, state.Persistent (value entry.1))
    (coveredRecursive :
      ∀ {headroom : Nat} {owned : List FVarId} {code : Code .impure},
        CoveredReadReady certified program runtime projectionIds primitives directContext
            returnType lowered.function signatures frame finalHeadroom pointers cells headroom
            owned code → 1 + headroom < 2 ^ 31 →
          CountedReturnRecursive program runtime primitives projectionIds directContext lowered
            functionContinuation executionContinuation targetLocals rootAllocation reserved
            rootMemory returnType sourceJoins sourceResult headroom finalHeadroom
            (fun state => CoveredFact frame owned state ∧ keeps state) code)
    {headroom : Nat} {owned : List FVarId} {code : Code .impure}
    (ready :
      PersistentReadReady certified program runtime projectionIds primitives directContext
        returnType lowered.function signatures frame finalHeadroom pointers cells headroom owned
        code)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, default⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (runs :
      CoveredCallRunsAboveWith keeps above program runtime projectionIds primitives signatures)
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    (bounded : 1 + headroom < 2 ^ 31) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom
      (fun state => CoveredFact frame owned state ∧ keeps state) code := by
  induction ready with
  | covered ready => exact coveredRecursive ready bounded
  | groundRead member valueShape objectType notCurrent infoRequired callMode referenceMode
      parameters signatureObject identifierResolution notLocal fresh _ nextRecursive =>
      exact LocatedEntryRelation.countedGroundReadLetRecursive
        (statics := ⟨pointers, staticValue⟩) valueShape objectType notCurrent infoRequired
        callMode referenceMode parameters signatureObject identifierResolution notLocal member
        placed (reads _ member)
        (fun holds =>
          ⟨holds.1.write_persistentShared fresh ((persists holds.2).1 _ member) _,
            keeping.write _ _ holds.2⟩)
        (nextRecursive bounded)
  | onceRead member valueShape surfaceEmission slotLowering readName notCurrent infoRequired
      callMode referenceMode parameters onceResolution cellIdentifiers slotResolution
      cellResolution initResolution notLocal onceMember separated stateOffset initDefined fresh _
      nextRecursive =>
      obtain ⟨_, initSymbol⟩ :=
        Global.ofDefinitions_findSymbol_of_name_mem program.input.publicNames
          program.input.definitions _ initDefined
      exact LocatedEntryRelation.countedOnceReadLetRecursive valueShape (valueTyped _ member)
        surfaceEmission slotLowering readName notCurrent infoRequired callMode referenceMode
        parameters onceResolution cellIdentifiers slotResolution cellResolution initResolution
        notLocal namesNodup onceMember separated stateOffset (filled member initSymbol)
        (onceReads _ member)
        (fun holds =>
          ⟨holds.1.write_persistentShared fresh ((persists holds.2).2 _ member) _,
            keeping.write _ _ holds.2⟩)
        (nextRecursive bounded)
  | projection projectionIds_eq certificate composites_eq valueShape objectType fresh _
      nextRecursive =>
      subst projectionIds_eq
      exact LocatedEntryRelation.countedProjectionLetRecursive certificate composites_eq
        functionNames compatibility valueShape objectType
        (fun holds _ _ =>
          ⟨⟨holds.1.1.write fresh, holds.1.2.1.write _ _, holds.1.2.2.write _ _⟩,
            keeping.write _ _ holds.2⟩)
        (nextRecursive bounded)
  | scalarLiteral directContext_eq literalRefinement valueShape scalarLiteral fresh _ _
      nextRecursive =>
      exact
        LocatedEntryRelation.countedScalarLiteralLetRecursive (certified := certified)
          ⟨directContext_eq⟩ literalRefinement valueShape scalarLiteral
          (fun holds evaluation => by
            obtain ⟨rfl, unheaped⟩ :=
              scalarLiteralLet_unheaped literalRefinement valueShape scalarLiteral evaluation
            exact ⟨⟨holds.1.1.writeOwned fresh unheaped, holds.1.2.1.write _ _,
              holds.1.2.2.write _ _⟩, keeping.write _ _ holds.2⟩)
          (nextRecursive bounded)
  | natural checkedProgramInput directContext_eq literalHeader literalRefinement valueShape range
      objectType fresh _ nextRecursive =>
      exact
        LocatedEntryRelation.countedNaturalLetRecursive (certified := certified)
          ⟨checkedProgramInput, directContext_eq, functionNames⟩ literalHeader literalRefinement
          valueShape range objectType
          (fun holds evaluation => by
            obtain ⟨rfl, unheaped⟩ :=
              naturalLet_unheaped literalRefinement valueShape range evaluation
            exact ⟨⟨holds.1.1.writeOwned fresh unheaped, holds.1.2.1.write _ _,
              holds.1.2.2.write _ _⟩, keeping.write _ _ holds.2⟩)
          (nextRecursive bounded)

  | boxedScalar directContext_eq boxHeader literalRefinement valueShape fit objectType fresh _
      nextRecursive =>
      exact
        LocatedEntryRelation.countedBoxedScalarLetRecursive (certified := certified)
          ⟨checkedProgramInput, directContext_eq, functionNames⟩ boxHeader literalRefinement
          valueShape fit objectType
          (fun holds evaluation => by
            obtain ⟨rfl, rfl⟩ := valueShape.evalLet_result evaluation
            exact ⟨⟨holds.1.1.writeOwnedShared fresh (by nofun) _, holds.1.2.1.write _ _,
              holds.1.2.2.write _ _⟩, keeping.write _ _ holds.2⟩)
          (nextRecursive bounded)
  | inc includes header small _ nextRecursive =>
      exact LocatedEntryRelation.coveredIncRecursiveWith (certified := certified) keeping
        includes checkedProgramInput header directTarget functionNames small
        (nextRecursive (by omega))
  | persistentInc _ nextRecursive =>
      exact LocatedEntryRelation.countedPersistentIncRecursive (nextRecursive bounded)
  | @reference _ owned _ kept declaration _ info _ _ includes directContext_eq setterHeader
      valueShape arguments_eq reference objectTypes reorder fresh _ nextRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts holds
      exact
        LocatedEntryRelation.countedReferenceConstructorLetRecursiveWith includes
          checkedProgramInput directContext_eq functionNames setterHeader valueShape reference
          bounded (fact := fun state => CoveredFact frame owned state ∧ keeps state)
          (nextFact := fun state =>
            CoveredFact frame (declaration.fvarId :: kept) state ∧ keeps state)
          (fun holds typed evaluation => by
            refine ⟨holds.1.constructorLet valueShape arguments_eq reference objectTypes reorder
              fresh typed.objectLocalsBoxed evaluation, keeping.write _ _ ?_⟩
            rw [valueShape] at evaluation
            obtain ⟨values, _, allocation⟩ :=
              (EvalLet.constructor_iff _ _ _ _ _ _ _).mp evaluation
            have kept := keeping.allocate info values
              (CertiLean.Source.Ownership.Invariant.Entry.below holds.1.1) holds.2
            rw [CertiLean.Runtime.ConstructorAllocation.allocate_of_reference reference
              allocation] at kept
            exact kept)
          (extra := fun _ _ _ => True) (fun _ _ _ _ _ => trivial)
          (by
            intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
              allocation targetMemory sourceState located
            exact withEntryPremises_append [_]
              (nextRecursive bounded reservedValid rootAvoids rootBelow localsUnreserved
                located))
          reservedValid rootAvoids rootBelow localsUnreserved located counts holds trivial
  | scalarSet includes directContext_eq setters littleEndian offsetFit aligned _ nextRecursive =>
      exact LocatedEntryRelation.countedOfTrueStep
        (setters.countedScalarSetRecursiveWith (certified := certified) includes
          ⟨checkedProgramInput, directContext_eq, functionNames⟩ littleEndian offsetFit aligned
          (fun holds step =>
            ⟨CoveredFact.scalarSet holds.1 step,
              keeping.scalarSet (CertiLean.Source.Ownership.Invariant.Entry.below holds.1.1)
                step holds.2⟩)
          (extra := fun _ _ _ => True) (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial))
        (nextRecursive bounded)
  | usizeSet includes directContext_eq setters indexFit _ nextRecursive =>
      exact LocatedEntryRelation.countedOfTrueStep
        (setters.countedUSizeSetRecursiveWith (certified := certified) includes
          ⟨checkedProgramInput, directContext_eq, functionNames⟩ indexFit
          (fun holds step =>
            ⟨CoveredFact.usizeSet holds.1 step,
              keeping.usizeSet (CertiLean.Source.Ownership.Invariant.Entry.below holds.1.1)
                step holds.2⟩)
          (extra := fun _ _ _ => True) (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial))
        (nextRecursive bounded)
  | call callLet notTail signature_eq arguments_eq parameterTypes resultTyped consumed_eq
      ownedIds reorder fresh _ _ nextRecursive =>
      exact LocatedEntryRelation.coveredCallLetRecursiveAboveWith keeping runs aboveAt callLet
        notTail signature_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder
        fresh bounded (nextRecursive (by omega))

end CertiLean.CompCert.V318.Concrete.Runtime

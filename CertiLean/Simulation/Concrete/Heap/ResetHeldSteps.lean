/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.ResetHeldBox
import CertiLean.Simulation.Concrete.Heap.ResetHeldDec

/-!
# Calls, boxes, releases, field copies, scalar sets and constructors before the reuse switch

In the body `let y := g m; dec m; jp reusejp z := body; cases f ...` of a `resetjp` join point,
call `let`s, boxed scalar `let`s, releases `dec m` of owned locals, `inc`s of owned locals, field
projections `let y := oproj[i] m; inc y` of owned locals, unboxed scalar literal `let`s, scalar
sets `sset x[n, offset] : type := y` and machine-word sets `uset x[n] := y` into owned locals,
constructor `let`s of owned locals, `Nat` literal `let`s and tagged boxes `let y := box x`
(`UInt8`, `UInt16`, `UInt32`) run, in any order, between the constructor and literal `let`s of
the reset block and its reuse switch.

* `ResetHeldReady`: that code, from the owned locals before it to the owned locals at the reuse
  switch, at the summed callee cost.
* `ResetBodyReady.toHeld`: the call `let`s and boxed scalar `let`s of `ResetBodyReady` before a
  reuse switch that is no `return` are such code, with no release.
* `LocatedEntryRelation.countedResetHeldCountedRecursive`: the code extends a counted simulation
  of the reuse switch at `ResetReuseEntryHeld` of the owned locals after it to one of the code at
  `ResetReuseEntryHeld` of the owned locals before it where the locals known counted are counted;
  `CountedLocatedRecursiveWith.of_countedNil` drops that fact when no local is known counted. Each step is one of
  `LocatedEntryRelation.countedHeldCallLetRecursive`,
  `LocatedEntryRelation.countedHeldBoxedScalarRecursive`,
  `LocatedEntryRelation.countedHeldDecRecursive`, `LocatedEntryRelation.countedHeldIncRecursive`
  and `LocatedEntryRelation.countedHeldProjectionIncRecursive`, and an unboxed scalar literal
  `let` is `LocatedEntryRelation.countedScalarLiteralLetRecursive`; a scalar set is
  `ScalarSetters.countedScalarSetRecursiveWith`, a machine-word set
  `ScalarSetters.countedUSizeSetRecursiveWith` and a tagged box
  `LocatedEntryRelation.countedHeldTaggedBoxCellsKeptRecursive`.
  `LocatedEntryRelation.countedResetHeldCellsRecursive` does it at `ResetReuseEntryHeldCells` of a
  list of open enclosing cells named by the frame, for code that calls no function unless that
  list is empty; the first is its case of no open cell.
  `LocatedEntryRelation.countedResetHeldCellsKeptRecursive` does it with a further fact beside
  `ResetReuseEntryHeldCells` that local writes away from a list of guarded locals, steps that keep
  the reads and the open cells, and scalar and machine-word sets keep, for steps that bind no
  guarded name; `LocatedEntryRelation.countedResetHeldCellsRecursive` is its case of the fact
  `True`. `LocatedEntryRelation.countedHeldIncCellsKeptRecursive`,
  `LocatedEntryRelation.countedHeldProjectionIncCellsKeptRecursive`,
  `LocatedEntryRelation.countedHeldNaturalCellsKeptRecursive` and
  `LocatedEntryRelation.countedHeldTaggedBoxCellsKeptRecursive` are its kept steps. These
  theorems on the whole code are in `CertiLean.Simulation.Concrete.Heap.ResetHeldStepsWith`,
  beside `LocatedEntryRelation.countedResetHeldCellsKeptRecursiveWith`, their form at a further
  entry premise; this module has the steps.
* `ResetReuseEntryHeldCells.reach_ne_cells`: a local of `HeldReach held` reads no open enclosing
  cell when the frame names each one, so an `inc` of it changes no open cell.
* `ResetReuseEntryHeldCells.writeFresh`: writing a local whose name no owned or masked local, token
  or flag has keeps `ResetReuseEntryHeldCells` at the same owned locals and open cells;
  `ResetReuseEntryHeld.writeFresh` is its case of no open cell.
* `ResetReuseEntryHeldCells.scalarSet`: a scalar set into any heap object keeps
  `ResetReuseEntryHeldCells` at the same owned locals and open cells;
  `ResetReuseEntryHeldCells.usizeSet` is the same for a machine-word set.
* `ResetCellFact.increment`, `ResetReuseEntryHeld.increment`: an `inc` of the value of a local that
  is not the token's adds its copies in front of the owned locals;
  `ResetReuseEntryHeld.incrementArms` asks that only on the fast arm. `ResetCellFact.increment` is
  the case `[cell]` of `ResetCellsFact.increment` (the module of the fact at several reuse cells).
* `HeldReach`, `ResetCellFact.reach_ne_cell`, `ResetReuseEntryHeld.incrementReach`: a local that is
  owned or reads a field of the object of an owned local is no reference to the reuse cell, so its
  `inc` adds its copies in front of the owned locals. `ResetCellsFact.reach_ne_cell` and
  `ResetReuseEntryHeldCells.incrementReach` do the same at several open cells, the enclosing ones
  named by the frame; the one-cell lemmas are their cases.
* `LocatedEntryRelation.countedHeldIncRecursive` and
  `LocatedEntryRelation.countedHeldProjectionIncRecursive`: an `inc` of such a local, and a field
  projection `let y := oproj[i] m` of an owned local `m` followed by `inc y`, extend a counted
  simulation at `ResetReuseEntryHeld` with the copies of the local in front of the owned locals.
  `LocatedEntryRelation.countedHeldIncCellsRecursive` and
  `LocatedEntryRelation.countedHeldProjectionIncCellsRecursive` do it at
  `ResetReuseEntryHeldCells`; the first two are their cases of no open enclosing cell.
* `LocatedEntryRelation.countedHeldProjectionRecursive`: a field projection `let y := oproj[i] m`
  extends a counted simulation at `ResetReuseEntryHeld` of the same owned locals.
  `LocatedEntryRelation.countedHeldProjectionCellsRecursive` does it at `ResetReuseEntryHeldCells`;
  the first is its case of no open enclosing cell.

It holds for every program, runtime, context, frame, list of locals, list of indices, size, token,
flag, set of signatures and state.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/-- `ResetHeldReady … caller signatures token flag masked inner known held code held' cost`: the
code `code` of a reset block before its reuse switch `inner`, from the owned locals `held`, with
the locals of `known` counted at its start, to the owned locals `held'`, at the summed callee cost
`cost`. An unboxed scalar literal `let` and a set keep `known` for the next step; every other step
asks nothing of it after it. A call `let` has the premises of
`ResetBodyReady.call`, is no tail call, and binds no name of `token`, `flag` or a masked local; a
boxed scalar `let` has the premises of `ResetBodyReady.boxedScalar` and binds none of those names;
a release `dec x` (count `1`, not persistent, no known object count) takes the owned local `x`
out of the owned locals; a nonpersistent `inc x n` of an owned local `x` (`n ≤ 0x10000`) adds `n`
copies of `x` at the cost `n`; a field projection `let y := oproj[i] m` of an owned local `m` at an
object type, whose `y` none of the owned locals, `token`, `flag` and the masked locals names, with
the nonpersistent `inc y n` after it adds `n` copies of `y` at the cost `n`; an unboxed scalar
literal `let` whose local none of the owned locals, `token`, `flag` and the masked locals names
keeps the owned locals; a scalar set `sset x[n, offset] : type := y` into an owned local `x` of
`known`, at a byte offset that fits in 32 bits and is aligned for `type`, keeps the owned locals; a machine-word
set `uset x[n] := y` into an owned local `x` of `known`, at an index that fits in 32 bits, keeps the owned
locals; a constructor `let y := ctor info xs` with a runtime field, whose arguments `xs` are owned
locals of object type and whose `y` none of the other owned locals, `token`, `flag` and the masked
locals names, puts `y` in the place of `xs` among the owned locals and asks nothing of `known` after it; a `let y := n` of a `Nat`
literal below `UInt32.size` at an object type, whose `y` none of the owned locals, `token`, `flag`
and the masked locals names, under the literal runtime header, puts `y` in front of the owned
locals; a box `let y := box x` at a type of `taggedBoxType?`, under the facts of `runtime`, its
header and `primitives` that the box needs (`TaggedBoxFacts`), whose `y` none of the owned locals,
`token`, `flag` and the masked locals names, puts `y` in front of the owned locals. -/
inductive ResetHeldReady {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface) (primitives : Runtime.Primitives)
    (directContext : Direct.Context) (caller : Clight.Function)
    (signatures : Name → Option (CountedSignature certified program runtime))
    (token flag : FVarId) (masked : List FVarId) (inner : Code .impure) :
    List FVarId → List FVarId → Code .impure → List FVarId → Nat → Prop where
  /-- The reuse switch. -/
  | done {known held : List FVarId} :
      ResetHeldReady certified program runtime primitives directContext caller signatures token flag
        masked inner known held inner held 0
  /-- A call `let` on owned locals before the rest. -/
  | call {known held consumed kept held' : List FVarId} {declaration : LetDecl .impure}
      {code : Code .impure} {signature : CountedSignature certified program runtime}
      {ids : List FVarId} {cost : Nat}
      (callLet :
        CallLet program directContext caller (CountedSignature.functions signatures) declaration)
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
      (ownedIds : ∀ id ∈ ids, id ∈ held)
      (reorder : held.Perm (consumed ++ kept))
      (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
      (resultBoxed :
        Direct.isObjectType signature.callee.declaration.type = false →
          ScalarLocal directContext declaration.fvarId)
      (notTail : Direct.isTailCall directContext (.let declaration code) = false)
      (tokenFresh : token.name ≠ declaration.fvarId.name)
      (flagFresh : flag.name ≠ declaration.fvarId.name)
      (maskedFresh : ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
      (rest :
        ResetHeldReady certified program runtime primitives directContext caller signatures token
          flag masked inner [] (declaration.fvarId :: kept) code held' cost) :
      ResetHeldReady certified program runtime primitives directContext caller signatures token flag
        masked inner known held (.let declaration code) held' (signature.cost + cost)
  /-- A boxed scalar `let` before the rest. -/
  | boxedScalar {known held held' : List FVarId} {declaration : LetDecl .impure}
      {code : Code .impure}
      {index cost : Nat}
      (valueShape : Clight1.BoxedScalarValue index declaration.value)
      (fit : index < 2 ^ 31)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : ∀ other ∈ held, other.name ≠ declaration.fvarId.name)
      (tokenFresh : token.name ≠ declaration.fvarId.name)
      (flagFresh : flag.name ≠ declaration.fvarId.name)
      (maskedFresh : ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
      (rest :
        ResetHeldReady certified program runtime primitives directContext caller signatures token
          flag masked inner [] (declaration.fvarId :: held) code held' cost) :
      ResetHeldReady certified program runtime primitives directContext caller signatures token flag
        masked inner known held (.let declaration code) held' cost
  /-- The release of an owned local before the rest. -/
  | dec {known held kept held' : List FVarId} {objectId : FVarId} {check : Bool}
      {code : Code .impure}
      {cost : Nat}
      (reorder : held.Perm (objectId :: kept))
      (rest :
        ResetHeldReady certified program runtime primitives directContext caller signatures token
          flag masked inner [] kept code held' cost) :
      ResetHeldReady certified program runtime primitives directContext caller signatures token flag
        masked inner known held (.dec objectId 1 check false none code) held' cost
  /-- A nonpersistent `inc` of an owned local before the rest. -/
  | inc {known held held' : List FVarId} {objectId : FVarId} {count : Nat} {check : Bool}
      {code : Code .impure} {cost : Nat}
      (member : objectId ∈ held)
      (small : count ≤ 0x10000)
      (rest :
        ResetHeldReady certified program runtime primitives directContext caller signatures token
          flag masked inner [] (List.replicate count objectId ++ held) code held' cost) :
      ResetHeldReady certified program runtime primitives directContext caller signatures token flag
        masked inner known held (.inc objectId count check false code) held' (count + cost)
  /-- A field projection `let y := oproj[i] m` of an owned local `m` at an object type and the
  nonpersistent `inc y` after it, before the rest. -/
  | projectionInc {known held held' : List FVarId} {declaration : LetDecl .impure} {index : Nat}
      {holder : FVarId} {count : Nat} {check : Bool} {code : Code .impure} {cost : Nat}
      (valueShape : declaration.value = .oproj index holder)
      (objectType : Direct.isObjectType declaration.type = true)
      (member : holder ∈ held)
      (fresh : ∀ other ∈ held, other.name ≠ declaration.fvarId.name)
      (tokenFresh : token.name ≠ declaration.fvarId.name)
      (flagFresh : flag.name ≠ declaration.fvarId.name)
      (maskedFresh : ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
      (small : count ≤ 0x10000)
      (rest :
        ResetHeldReady certified program runtime primitives directContext caller signatures token
          flag masked inner [] (List.replicate count declaration.fvarId ++ held) code held' cost) :
      ResetHeldReady certified program runtime primitives directContext caller signatures token flag
        masked inner known held (.let declaration (.inc declaration.fvarId count check false code))
        held'
        (count + cost)
  /-- An unboxed scalar literal `let` (`uint8` to `usize`) before the rest, whose local none of
  the owned locals, `token`, `flag` and the masked locals names; the local is not owned. -/
  | scalarLiteral {known held held' : List FVarId} {declaration : LetDecl .impure}
      {code : Code .impure}
      {literal : LitValue} {cost : Nat}
      (valueShape : declaration.value = .lit literal)
      (isScalar : LiteralLowering.IsScalarLiteral literal)
      (fresh : ∀ other ∈ held, other.name ≠ declaration.fvarId.name)
      (tokenFresh : token.name ≠ declaration.fvarId.name)
      (flagFresh : flag.name ≠ declaration.fvarId.name)
      (maskedFresh : ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
      (rest :
        ResetHeldReady certified program runtime primitives directContext caller signatures token
          flag masked inner known held code held' cost) :
      ResetHeldReady certified program runtime primitives directContext caller signatures token flag
        masked inner known held (.let declaration code) held' cost
  /-- A scalar set `sset x[n, offset] : type := y` into an owned local `x` of `known` before the
  rest, at a byte offset that fits in 32 bits and is aligned for `type`; the owned locals and the
  locals known counted are unchanged. -/
  | scalarSet {known held held' : List FVarId} {objectId valueId : FVarId} {wordIndex offset : Nat}
      {type : Expr} {code : Code .impure} {cost : Nat}
      (member : objectId ∈ held)
      (counted : objectId ∈ known)
      (offsetFit : 8 * wordIndex + offset < UInt32.size)
      (aligned :
        Int.ofNat (8 + 8 * wordIndex + offset) % ScalarSetRuntimeLayer.storeAlignment type = 0)
      (rest :
        ResetHeldReady certified program runtime primitives directContext caller signatures token
          flag masked inner known held code held' cost) :
      ResetHeldReady certified program runtime primitives directContext caller signatures token flag
        masked inner known held (.sset objectId wordIndex offset valueId type code) held' cost
  /-- A machine-word set `uset x[n] := y` into an owned local `x` of `known` before the rest, at
  an index that fits in 32 bits; the owned locals and the locals known counted are unchanged. -/
  | usizeSet {known held held' : List FVarId} {objectId valueId : FVarId} {index : Nat}
      {code : Code .impure} {cost : Nat}
      (member : objectId ∈ held)
      (counted : objectId ∈ known)
      (indexFit : index < UInt32.size)
      (rest :
        ResetHeldReady certified program runtime primitives directContext caller signatures token
          flag masked inner known held code held' cost) :
      ResetHeldReady certified program runtime primitives directContext caller signatures token flag
        masked inner known held (.uset objectId index valueId code) held' cost
  /-- A constructor `let y := ctor info xs` with a runtime field before the rest, whose arguments
  `xs` are the owned locals `consumed` of object type (the owned locals are a reordering of
  `consumed ++ kept`), whose `y` none of `kept`, `token`, `flag` and the masked locals names; `y` is
  owned in front of `kept`. -/
  | constructor {known held consumed kept held' : List FVarId} {declaration : LetDecl .impure}
      {code : Code .impure} {info : CtorInfo} {arguments : Array (Arg .impure)} {cost : Nat}
      (valueShape : declaration.value = .ctor info arguments)
      (arguments_eq : arguments.toList = consumed.map fun id => (.fvar id : Arg .impure))
      (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
      (objectTypes :
        ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
          Direct.isObjectType type = true)
      (reorder : held.Perm (consumed ++ kept))
      (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
      (tokenFresh : token.name ≠ declaration.fvarId.name)
      (flagFresh : flag.name ≠ declaration.fvarId.name)
      (maskedFresh : ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
      (rest :
        ResetHeldReady certified program runtime primitives directContext caller signatures token
          flag masked inner [] (declaration.fvarId :: kept) code held' cost) :
      ResetHeldReady certified program runtime primitives directContext caller signatures token flag
        masked inner known held (.let declaration code) held' cost
  /-- A `let y := n` of a `Nat` literal below `UInt32.size` at an object type, whose `y` none of
  the owned locals, `token`, `flag` and the masked locals names, under the literal runtime header;
  `y` is owned in front of the owned locals. -/
  | natural {known held held' : List FVarId} {declaration : LetDecl .impure} {code : Code .impure}
      {literal cost : Nat}
      (valueShape : declaration.value = .lit (.nat literal))
      (range : literal < UInt32.size)
      (objectType : Direct.isObjectType declaration.type = true)
      (literalHeader :
        Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
      (fresh : ∀ other ∈ held, other.name ≠ declaration.fvarId.name)
      (tokenFresh : token.name ≠ declaration.fvarId.name)
      (flagFresh : flag.name ≠ declaration.fvarId.name)
      (maskedFresh : ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
      (rest :
        ResetHeldReady certified program runtime primitives directContext caller signatures token
          flag masked inner [] (declaration.fvarId :: held) code held' cost) :
      ResetHeldReady certified program runtime primitives directContext caller signatures token flag
        masked inner known held (.let declaration code) held' cost
  /-- A box `let y := box x` at a type whose boxes are tagged words (`taggedBoxType?`: `UInt8`,
  `UInt16`, `UInt32`) before the rest, under the facts `facts` of the runtime, its header and
  `primitives` that the box needs, whose `y` none of the owned locals, `token`, `flag` and the
  masked locals names; `y` is owned in front of the owned locals. -/
  | taggedBox {known held held' : List FVarId} {declaration : LetDecl .impure} {code : Code .impure}
      {sourceType : Expr} {valueId : FVarId} {cost : Nat}
      (facts : TaggedBoxFacts runtime runtimeHeader primitives)
      (valueShape : declaration.value = .box sourceType valueId)
      (tagged : taggedBoxType? sourceType = true)
      (fresh : ∀ other ∈ held, other.name ≠ declaration.fvarId.name)
      (tokenFresh : token.name ≠ declaration.fvarId.name)
      (flagFresh : flag.name ≠ declaration.fvarId.name)
      (maskedFresh : ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
      (rest :
        ResetHeldReady certified program runtime primitives directContext caller signatures token
          flag masked inner [] (declaration.fvarId :: held) code held' cost) :
      ResetHeldReady certified program runtime primitives directContext caller signatures token flag
        masked inner known held (.let declaration code) held' cost

/-- Writing a local whose name none of `held`, `masked`, `token` and `flag` has keeps
`ResetReuseEntryHeldCells` at the same owned locals, for every context, frame, lists of locals and
indices, size, token, flag, list of open cells, state and value: on both arms by
`ResetCellsFact.write` (on the fast arm the reuse cell and the reads of `masked` stay), and on the
slow arm by `ObjectLocalsBoxed.write_fresh`. -/
theorem ResetReuseEntryHeldCells.writeFresh {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag localId : FVarId} {cells : List CertiLean.Runtime.Address}
    {state : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds :
      ResetReuseEntryHeldCells context frame held masked indices size token flag cells state)
    (fresh : ∀ other ∈ held, other.name ≠ localId.name)
    (maskedFresh : ∀ other ∈ masked, other.name ≠ localId.name)
    (tokenFresh : token.name ≠ localId.name) (flagFresh : flag.name ≠ localId.name) :
    ResetReuseEntryHeldCells context frame held masked indices size token flag cells
      (state.write localId value) := by
  have reads : ∀ id : FVarId, id.name ≠ localId.name →
      (state.write localId value).read id = state.read id := fun id ne =>
    CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ ne
  rcases holds with ⟨cell, fields, flagRead, cellFact, tokenRead, stored, maskedReads, nonScalar,
      length⟩ |
    ⟨flagRead, covered, boxed⟩
  · left
    have written := cellFact.write (localId := localId) (value := value)
      (fun other member => by
        rcases List.mem_cons.mp member with rfl | member
        · exact tokenFresh
        · exact fresh other member)
    refine ⟨cell, fields, (reads flag flagFresh).trans flagRead, written,
      (reads token tokenFresh).trans tokenRead, stored, ?_, nonScalar, length⟩
    exact (List.map_congr_left fun other member =>
      reads other (maskedFresh other member)).trans maskedReads
  · right
    exact ⟨(reads flag flagFresh).trans flagRead, covered.write fresh, boxed.write_fresh fresh⟩

/-- A scalar set into any heap object keeps `ResetReuseEntryHeldCells` at the same owned locals,
for every context, frame, lists of locals and indices, size, token, flag, list of open cells, byte
order, object, value and pair of states: the store changes no local, so on both arms
`ResetCellsFact.scalarSet` holds and every read stays; on the fast arm the reuse cell keeps its
object fields (`withScalarBytes_payload` when the store is into the cell), and on the slow arm
`ObjectLocalsBoxed.of_read` keeps the boxed locals. -/
theorem ResetReuseEntryHeldCells.scalarSet {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId} {cells : List CertiLean.Runtime.Address}
    {byteOrder : CertiLean.Runtime.ByteOrder} {object value : CertiLean.Runtime.Value}
    {wordIndex offset : Nat} {type : Expr} {state later : CertiLean.Runtime.State}
    (holds :
      ResetReuseEntryHeldCells context frame held masked indices size token flag cells state)
    (step :
      CertiLean.Runtime.ScalarSet byteOrder object wordIndex offset value type state later) :
    ResetReuseEntryHeldCells context frame held masked indices size token flag cells later := by
  have reads : ∀ id : FVarId, later.read id = state.read id := by
    cases step
    intro id
    rfl
  rcases holds with ⟨cell, fields, flagRead, cellFact, tokenRead, stored, maskedReads, nonScalar,
      length⟩ |
    ⟨flagRead, covered, boxed⟩
  · left
    refine ⟨cell, fields, (reads flag).trans flagRead, cellFact.scalarSet step,
      (reads token).trans tokenRead, ?_,
      (List.map_congr_left fun other _ => reads other).trans maskedReads, nonScalar, length⟩
    obtain ⟨cellObject, usizeFields, scalarBytes, lookup, payload⟩ := stored
    have kept : ∀ {address : CertiLean.Runtime.Address}
        {stepObject : CertiLean.Runtime.HeapObject}
        {objectFields' : List CertiLean.Runtime.Value} {usizeFields' : List UInt64}
        {scalarBytes' bytes : List UInt8},
        state.heap address = some stepObject →
          stepObject.payload = .constructor objectFields' usizeFields' scalarBytes' →
            offset + bytes.length ≤ scalarBytes'.length →
              ∃ storedObject usizeFields'' scalarBytes'',
                (state.replaceObject address (stepObject.withScalarBytes offset bytes)).heap
                    cell = some storedObject ∧
                  storedObject.payload = .constructor fields usizeFields'' scalarBytes'' := by
      intro address stepObject objectFields' usizeFields' scalarBytes' bytes lookup' payload'
        bound
      by_cases same : cell = address
      · subst same
        rw [lookup] at lookup'
        cases lookup'
        rw [payload] at payload'
        cases payload'
        exact ⟨_, _, _, CertiLean.Runtime.Heap.insert_self _ _ _,
          withScalarBytes_payload _ payload bound⟩
      · exact ⟨cellObject, usizeFields, scalarBytes,
          (CertiLean.Runtime.Heap.insert_other _ _ _ _ same).trans lookup, payload⟩
    cases step with
    | constructor lookup' payload' _ _ _ bound => exact kept lookup' payload' bound
  · right
    exact ⟨(reads flag).trans flagRead, covered.scalarSet step, boxed.of_read reads⟩

/-- A machine-word set into any heap object keeps `ResetReuseEntryHeldCells` at the same owned
locals, for every context, frame, lists of locals and indices, size, token, flag, list of open
cells, object, index, value and pair of states: the store changes no local, so on both arms
`ResetCellsFact.usizeSet` holds and every read stays; on the fast arm the reuse cell keeps its
object fields (`withUSizeField_payload` when the store is into the cell), and on the slow arm
`ObjectLocalsBoxed.of_read` keeps the boxed locals. -/
theorem ResetReuseEntryHeldCells.usizeSet {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId} {cells : List CertiLean.Runtime.Address}
    {object value : CertiLean.Runtime.Value} {index : Nat}
    {state later : CertiLean.Runtime.State}
    (holds :
      ResetReuseEntryHeldCells context frame held masked indices size token flag cells state)
    (step : CertiLean.Runtime.USizeSet object index value state later) :
    ResetReuseEntryHeldCells context frame held masked indices size token flag cells later := by
  have reads : ∀ id : FVarId, later.read id = state.read id := by
    cases step
    intro id
    rfl
  rcases holds with ⟨cell, fields, flagRead, cellFact, tokenRead, stored, maskedReads, nonScalar,
      length⟩ |
    ⟨flagRead, covered, boxed⟩
  · left
    refine ⟨cell, fields, (reads flag).trans flagRead, cellFact.usizeSet step,
      (reads token).trans tokenRead, ?_,
      (List.map_congr_left fun other _ => reads other).trans maskedReads, nonScalar, length⟩
    obtain ⟨cellObject, usizeFields, scalarBytes, lookup, payload⟩ := stored
    have kept : ∀ {address : CertiLean.Runtime.Address}
        {stepObject : CertiLean.Runtime.HeapObject}
        {objectFields' : List CertiLean.Runtime.Value} {usizeFields' : List UInt64}
        {scalarBytes' : List UInt8} {fieldIndex : Nat} {word : UInt64},
        state.heap address = some stepObject →
          stepObject.payload = .constructor objectFields' usizeFields' scalarBytes' →
            ∃ storedObject usizeFields'' scalarBytes'',
              (state.replaceObject address (stepObject.withUSizeField fieldIndex word)).heap
                  cell = some storedObject ∧
                storedObject.payload = .constructor fields usizeFields'' scalarBytes'' := by
      intro address stepObject objectFields' usizeFields' scalarBytes' fieldIndex word lookup'
        payload'
      by_cases same : cell = address
      · subst same
        rw [lookup] at lookup'
        cases lookup'
        rw [payload] at payload'
        cases payload'
        exact ⟨_, _, _, CertiLean.Runtime.Heap.insert_self _ _ _,
          withUSizeField_payload _ payload _ _⟩
      · exact ⟨cellObject, usizeFields, scalarBytes,
          (CertiLean.Runtime.Heap.insert_other _ _ _ _ same).trans lookup, payload⟩
    cases step with
    | constructor lookup' payload' _ _ => exact kept lookup' payload'
  · right
    exact ⟨(reads flag).trans flagRead, covered.usizeSet step, boxed.of_read reads⟩

/-- Writing a local whose name none of `held`, `masked`, `token` and `flag` has keeps
`ResetReuseEntryHeld` at the same owned locals, for every context, frame, lists of locals and
indices, size, token, flag, state and value: the case of no open cell of
`ResetReuseEntryHeldCells.writeFresh`. -/
theorem ResetReuseEntryHeld.writeFresh {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag localId : FVarId} {state : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value}
    (holds : ResetReuseEntryHeld context frame held masked indices size token flag state)
    (fresh : ∀ other ∈ held, other.name ≠ localId.name)
    (maskedFresh : ∀ other ∈ masked, other.name ≠ localId.name)
    (tokenFresh : token.name ≠ localId.name) (flagFresh : flag.name ≠ localId.name) :
    ResetReuseEntryHeld context frame held masked indices size token flag
      (state.write localId value) :=
  ResetReuseEntryHeldCells.writeFresh (holds := holds) fresh maskedFresh tokenFresh
    flagFresh

/-- A nonpersistent `inc` by `count` of the value of the local `objectId` keeps the fast-arm fact
with `count` copies of `objectId` in front of the owned locals, for every frame, list of owned
locals, cell, pending fields, state and value, when the value is no reference to the reuse cell
(`notCell`) and the single-threaded count stays below `2 ^ 31` (`room`): `ResetCellsFact.increment`
at `[cell]`. -/
theorem ResetCellFact.increment {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cell : CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {state later : CertiLean.Runtime.State} {objectId : FVarId}
    {value : CertiLean.Runtime.Value} {count : Nat} {check : Bool}
    (holds : ResetCellFact frame owned cell pending state)
    (read : state.read objectId = some value)
    (step : CertiLean.Runtime.Increment value count check false state later)
    (notCell : value ≠ .heap cell)
    (room : ∀ address object references, value = .heap address →
      state.heap address = some object →
        object.header.references = .singleThreaded references → references + count < 2 ^ 31) :
    ResetCellFact frame (List.replicate count objectId ++ owned) cell pending later :=
  ResetCellsFact.increment (holds := holds) read step
    (fun _ member => by rw [List.mem_singleton.mp member]; exact notCell) room

/-- `HeldReach held objectId state`: the local `objectId` is one of the owned locals `held`, or it
reads in `state` a synchronous child of the object that an owned local of `held` reads, as the
result of a field projection `let y := oproj[i] m` of an owned local `m` does. -/
def HeldReach (held : List FVarId) (objectId : FVarId) (state : CertiLean.Runtime.State) :
    Prop :=
  objectId ∈ held ∨
    ∃ holder ∈ held, ∃ address object children value,
      state.read holder = some (.heap address) ∧ state.heap address = some object ∧
        object.payload.synchronousChildren? = some children ∧
          state.read objectId = some value ∧ value ∈ children

/-- With the reuse cells `cells` open and no pending field, a local of `HeldReach reached` reads
no reference to an open cell `cell`, for every frame, list of owned locals, list of cells, list of
locals `reached`, cell, state and value, when no local of `reached` reads an open cell (`away`):
the object that a local of `reached` reads is then outside the cells, and no synchronous child of
an object outside the cells is `.heap cell` (`ResetCellsFact.child_ne_cell`). -/
theorem ResetCellsFact.reach_ne_cell {frame : List CertiLean.Runtime.Value}
    {owned reached : List FVarId} {cells : List CertiLean.Runtime.Address} {objectId : FVarId}
    {cell : CertiLean.Runtime.Address} {state : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value}
    (holds : ResetCellsFact frame owned cells [] state) (member : cell ∈ cells)
    (away : ∀ other ∈ cells, ∀ value ∈ reached.filterMap state.read, value ≠ .heap other)
    (reach : HeldReach reached objectId state) (read : state.read objectId = some value) :
    value ≠ .heap cell := by
  unfold HeldReach at reach
  rcases reach with found | ⟨holder, found, address, object, children, child, holderRead,
      lookup, synchronous, childRead, childMember⟩
  · exact away cell member value (List.mem_filterMap.mpr ⟨objectId, found, read⟩)
  · rw [read, Option.some.injEq] at childRead
    rw [← childRead] at childMember
    exact holds.child_ne_cell member (fun inside => away address inside (.heap address)
      (List.mem_filterMap.mpr ⟨holder, found, holderRead⟩) rfl) lookup synchronous value
      childMember

/-- On the fast arm whose token reads the reuse cell `cell`, a local of `HeldReach held` reads no
reference to `cell`, for every frame, list of owned locals, token, cell, state and value: no owned
local of `held` reads it (`ResetCellFact.away`), so it is `ResetCellsFact.reach_ne_cell` at
`[cell]`. -/
theorem ResetCellFact.reach_ne_cell {frame : List CertiLean.Runtime.Value} {held : List FVarId}
    {token objectId : FVarId} {cell : CertiLean.Runtime.Address}
    {state : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds : ResetCellFact frame (token :: held) cell [] state)
    (tokenRead : state.read token = some (.heap cell)) (reach : HeldReach held objectId state)
    (read : state.read objectId = some value) : value ≠ .heap cell :=
  ResetCellsFact.reach_ne_cell (holds := holds) List.mem_cons_self
    (fun other member found found_member => by
      rw [List.mem_singleton.mp member]
      exact holds.away tokenRead found (List.mem_append_left _ found_member))
    reach read

/-- A nonpersistent `inc` by `count` of the value of the local `objectId` keeps
`ResetReuseEntryHeldCells` with `count` copies of `objectId` in front of `held`, for every
context, frame, lists of locals and indices, size, token, flag, list of open cells, state and
value, when the value is no reference to an open reuse cell (`notCell` on the fast arm, with the
reuse cell, and `slowNotCell` on the slow arm), the single-threaded count stays below `2 ^ 31`
(`room`) and on the slow arm a scalar value has no object type (`valueBoxed`): on both arms by
`ResetCellsFact.increment` (on the fast arm the reuse cell stays). The `inc` keeps the value of
every local, so the reads of the masked locals, the token and the flag stay. -/
theorem ResetReuseEntryHeldCells.incrementArms {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag objectId : FVarId} {cells : List CertiLean.Runtime.Address}
    {state later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value} {count : Nat}
    {check : Bool}
    (holds :
      ResetReuseEntryHeldCells context frame held masked indices size token flag cells state)
    (read : state.read objectId = some value)
    (step : CertiLean.Runtime.Increment value count check false state later)
    (notCell : ∀ {cell : CertiLean.Runtime.Address},
      ResetCellsFact frame (token :: held) (cell :: cells) [] state →
        state.read token = some (.heap cell) → ∀ other ∈ cell :: cells, value ≠ .heap other)
    (slowNotCell :
      ResetCellsFact frame held cells [] state → ∀ other ∈ cells, value ≠ .heap other)
    (room : ∀ address object references, value = .heap address →
      state.heap address = some object →
        object.header.references = .singleThreaded references → references + count < 2 ^ 31)
    (valueBoxed : ∀ {scalar : CertiLean.Runtime.Scalar} {type : Expr},
      ResetCellsFact frame held cells [] state → ObjectLocalsBoxed context held state →
        value = .scalar scalar → context.localType objectId = some type →
          Direct.isObjectType type = false) :
    ResetReuseEntryHeldCells context frame (List.replicate count objectId ++ held) masked indices
      size token flag cells later := by
  have same : later.read = state.read :=
    funext (CertiLean.Runtime.Increment.preserves_read value count check false state later step)
  rcases holds with ⟨cell, fields, flagRead, cellFact, tokenRead,
      ⟨object, usizeFields, scalarBytes, lookup, payload⟩, maskedReads, nonScalar, length⟩ |
    ⟨flagRead, covered, boxed⟩
  · left
    specialize notCell cellFact tokenRead
    have stays : later.heap cell = state.heap cell := by
      cases step with
      | taggedChecked => rfl
      | heap hlookup =>
          rename_i found address
          have ne : cell ≠ address := fun h => notCell cell List.mem_cons_self (h ▸ rfl)
          simp [CertiLean.Runtime.State.replaceObject,
            CertiLean.Runtime.Heap.insert_other _ _ _ _ ne]
    have raised := cellFact.increment read step notCell room
    refine ⟨cell, fields, by rw [same]; exact flagRead,
      raised.perm (List.perm_middle.filterMap _), by rw [same]; exact tokenRead,
      ⟨object, usizeFields, scalarBytes, stays.trans lookup, payload⟩,
      by rw [same]; exact maskedReads, nonScalar, length⟩
  · right
    refine ⟨by rw [same]; exact flagRead, covered.increment read step (slowNotCell covered) room,
      ?_⟩
    intro id scalar type member read' typed
    rw [same] at read'
    rcases List.mem_append.mp member with member | member
    · cases List.eq_of_mem_replicate member
      rw [read] at read'
      exact valueBoxed covered boxed (Option.some.inj read') typed
    · exact boxed member read' typed

/-- A nonpersistent `inc` by `count` of the value of the local `objectId` keeps
`ResetReuseEntryHeld` with `count` copies of `objectId` in front of `held`, for every context,
frame, lists of locals and indices, size, token, flag, state and value, when on the fast arm the
value is no reference to the reuse cell (`notCell`), the single-threaded count stays below
`2 ^ 31` (`room`) and on the slow arm a scalar value has no object type (`valueBoxed`): the case of
no open cell of `ResetReuseEntryHeldCells.incrementArms`. -/
theorem ResetReuseEntryHeld.incrementArms {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag objectId : FVarId} {state later : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value} {count : Nat} {check : Bool}
    (holds : ResetReuseEntryHeld context frame held masked indices size token flag state)
    (read : state.read objectId = some value)
    (step : CertiLean.Runtime.Increment value count check false state later)
    (notCell : ∀ {cell : CertiLean.Runtime.Address},
      ResetCellFact frame (token :: held) cell [] state → state.read token = some (.heap cell) →
        value ≠ .heap cell)
    (room : ∀ address object references, value = .heap address →
      state.heap address = some object →
        object.header.references = .singleThreaded references → references + count < 2 ^ 31)
    (valueBoxed : ∀ {scalar : CertiLean.Runtime.Scalar} {type : Expr},
      CoveredFact frame held state → ObjectLocalsBoxed context held state →
        value = .scalar scalar → context.localType objectId = some type →
          Direct.isObjectType type = false) :
    ResetReuseEntryHeld context frame (List.replicate count objectId ++ held) masked indices size
      token flag later :=
  ResetReuseEntryHeldCells.incrementArms (holds := holds) read step
    (fun cellFact tokenRead other member => by
      rw [List.mem_singleton.mp member]
      exact notCell cellFact tokenRead)
    (fun _ _ member => absurd member List.not_mem_nil) room
    (fun covered boxed => valueBoxed (ResetCellsFact.nil_iff.mp covered) boxed)

/-- A nonpersistent `inc` by `count` of the value of the local `objectId` keeps
`ResetReuseEntryHeld` with `count` copies of `objectId` in front of `held`, for every context,
frame, lists of locals and indices, size, token, flag, state and value, when the value is not the
token's (`notToken`), the single-threaded count stays below `2 ^ 31` (`room`) and a scalar value
has no object type (`valueBoxed`): on the fast arm by `ResetCellFact.increment` (the reuse cell
stays), on the slow arm by the increments of the covered fact. The `inc` keeps the value of every
local, so the reads of the masked locals, the token and the flag stay. It is
`ResetReuseEntryHeld.incrementArms`. -/
theorem ResetReuseEntryHeld.increment {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag objectId : FVarId} {state later : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value} {count : Nat} {check : Bool}
    (holds : ResetReuseEntryHeld context frame held masked indices size token flag state)
    (read : state.read objectId = some value)
    (step : CertiLean.Runtime.Increment value count check false state later)
    (notToken : state.read token ≠ some value)
    (room : ∀ address object references, value = .heap address →
      state.heap address = some object →
        object.header.references = .singleThreaded references → references + count < 2 ^ 31)
    (valueBoxed : ∀ {scalar : CertiLean.Runtime.Scalar} {type : Expr},
      value = .scalar scalar → context.localType objectId = some type →
        Direct.isObjectType type = false) :
    ResetReuseEntryHeld context frame (List.replicate count objectId ++ held) masked indices size
      token flag later :=
  holds.incrementArms read step (fun _ tokenRead same => notToken (by rw [tokenRead, same])) room
    (fun _ _ => valueBoxed)

/-- A nonpersistent `inc` by `count` of the value of a local of `HeldReach held` keeps
`ResetReuseEntryHeldCells` with `count` copies of it in front of `held`, for every context, frame,
lists of locals and indices, size, token, flag, list of open cells, state and value, when the frame
names every open enclosing cell (`named`) and the single-threaded count stays below `2 ^ 31`
(`room`). It is `ResetReuseEntryHeldCells.incrementArms`: no owned local of `held` reads an open
cell (`ResetCellsFact.away` for the reuse cell, `ResetCellsFact.away_frame` for the enclosing
ones), so the value is no reference to one (`ResetCellsFact.reach_ne_cell`); on the slow arm an
owned local of object type holds no unboxed scalar (`ObjectLocalsBoxed`) and no synchronous child
of an object outside the cells is an unboxed scalar (`ResetCellsFact.present`). -/
theorem ResetReuseEntryHeldCells.incrementReach {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag objectId : FVarId} {cells : List CertiLean.Runtime.Address}
    {state later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value} {count : Nat}
    {check : Bool}
    (holds :
      ResetReuseEntryHeldCells context frame held masked indices size token flag cells state)
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    (read : state.read objectId = some value)
    (step : CertiLean.Runtime.Increment value count check false state later)
    (reach : HeldReach held objectId state)
    (room : ∀ address object references, value = .heap address →
      state.heap address = some object →
        object.header.references = .singleThreaded references → references + count < 2 ^ 31) :
    ResetReuseEntryHeldCells context frame (List.replicate count objectId ++ held) masked indices
      size token flag cells later := by
  have slowAway : ResetCellsFact frame held cells [] state →
      ∀ other ∈ cells, ∀ found ∈ held.filterMap state.read, found ≠ .heap other :=
    fun covered other member found foundMember =>
      covered.away_frame member (named other member) found foundMember
  refine holds.incrementArms read step
    (fun cellFact tokenRead other member => cellFact.reach_ne_cell member
      (fun other member found foundMember => by
        rcases List.mem_cons.mp member with rfl | member
        · exact cellFact.away tokenRead found (List.mem_append_left _ foundMember)
        · obtain ⟨holder, holderMember, holderRead⟩ := List.mem_filterMap.mp foundMember
          exact cellFact.away_frame (List.mem_cons_of_mem _ member) (named other member) found
            (List.mem_filterMap.mpr ⟨holder, List.mem_cons_of_mem _ holderMember, holderRead⟩))
      reach read)
    (fun covered other member => covered.reach_ne_cell member (slowAway covered) reach read)
    room ?_
  intro scalar type covered boxed scalarValue typed
  unfold HeldReach at reach
  rcases reach with member | ⟨holder, holderMember, address, object, children, child, holderRead,
      lookup, synchronous, childRead, childMember⟩
  · exact boxed member (by rw [read, scalarValue]) typed
  · have outside : address ∉ cells := fun inside => slowAway covered address inside
      (.heap address) (List.mem_filterMap.mpr ⟨holder, holderMember, holderRead⟩) rfl
    obtain ⟨found, foundChildren, present⟩ := covered.present address object outside lookup
    rw [synchronous, Option.some.injEq] at foundChildren
    rw [read, Option.some.injEq] at childRead
    have alive := present child (by rw [← foundChildren]; exact childMember)
    rw [← childRead, scalarValue] at alive
    exact (alive : False).elim

/-- When the frame names every open enclosing cell (`named`), a local of `HeldReach held` reads
no reference to an open cell of `cells`, for every context, frame, lists of locals and indices,
size, token, flag, list of cells, state and value: on the fast arm no owned local of `token :: held`
reads one (`ResetCellsFact.away` for the reuse cell, `ResetCellsFact.away_frame` for the others),
on the slow arm none of `held` does (`ResetCellsFact.away_frame`), and so
`ResetCellsFact.reach_ne_cell`. -/
theorem ResetReuseEntryHeldCells.reach_ne_cells {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag objectId : FVarId} {cells : List CertiLean.Runtime.Address}
    {state : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds :
      ResetReuseEntryHeldCells context frame held masked indices size token flag cells state)
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    (reach : HeldReach held objectId state) (read : state.read objectId = some value) :
    ∀ other ∈ cells, value ≠ .heap other := by
  intro other member
  rcases holds with ⟨cell, -, -, cellFact, tokenRead, -⟩ | ⟨-, covered, -⟩
  · refine cellFact.reach_ne_cell (List.mem_cons_of_mem _ member) (fun other member found
        foundMember => ?_) reach read
    rcases List.mem_cons.mp member with rfl | member
    · exact cellFact.away tokenRead found (List.mem_append_left _ foundMember)
    · obtain ⟨holder, holderMember, holderRead⟩ := List.mem_filterMap.mp foundMember
      exact cellFact.away_frame (List.mem_cons_of_mem _ member) (named other member) found
        (List.mem_filterMap.mpr ⟨holder, List.mem_cons_of_mem _ holderMember, holderRead⟩)
  · exact covered.reach_ne_cell member (fun other member found foundMember =>
      covered.away_frame member (named other member) found foundMember) reach read

/-- A nonpersistent `inc` by `count` of the value of a local of `HeldReach held` keeps
`ResetReuseEntryHeld` with `count` copies of it in front of `held`, for every context, frame,
lists of locals and indices, size, token, flag, state and value, when the single-threaded count
stays below `2 ^ 31` (`room`): the case of no open enclosing cell of
`ResetReuseEntryHeldCells.incrementReach`. -/
theorem ResetReuseEntryHeld.incrementReach {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag objectId : FVarId} {state later : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value} {count : Nat} {check : Bool}
    (holds : ResetReuseEntryHeld context frame held masked indices size token flag state)
    (read : state.read objectId = some value)
    (step : CertiLean.Runtime.Increment value count check false state later)
    (reach : HeldReach held objectId state)
    (room : ∀ address object references, value = .heap address →
      state.heap address = some object →
        object.header.references = .singleThreaded references → references + count < 2 ^ 31) :
    ResetReuseEntryHeld context frame (List.replicate count objectId ++ held) masked indices size
      token flag later :=
  ResetReuseEntryHeldCells.incrementReach (holds := holds)
    (fun _ member => absurd member List.not_mem_nil) read step reach room

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**A field projection before the reuse switch of a reset block, with open enclosing cells.** A
`let y := oproj[i] m` at an object type extends a counted simulation of its continuation `next`
from `headroom` at `ResetReuseEntryHeldCells` of the owned locals `held` to one of the `let` at the
same fact, with the same frame, masked locals, indices, size, token, flag and open cells `cells`,
at the same result relation, execution continuation, lexical root `root` and Clight tail
`clightTail`, for every program, runtime, primitives, context, frame, list of locals, list of
indices, list of cells and headroom, when `y` has a name that none of `held`, `masked`, `token`
and `flag` has. It is `countedProjectionLetRecursive`: the `let` keeps the heap and writes `y`
(`ResetReuseEntryHeldCells.writeFresh`); `y` is not owned until an `inc`.
-/
theorem LocatedEntryRelation.countedHeldProjectionCellsRecursive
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement} {cells : List CertiLean.Runtime.Address}
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {declaration : LetDecl .impure} {next : Code .impure} {index : Nat} {objectId : FVarId}
    (valueShape : declaration.value = .oproj index objectId)
    (objectType : Direct.isObjectType declaration.type = true)
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId}
    (fresh : ∀ other ∈ held, other.name ≠ declaration.fvarId.name)
    (maskedFresh : ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
    (tokenFresh : token.name ≠ declaration.fvarId.name)
    (flagFresh : flag.name ≠ declaration.fvarId.name)
    {headroom : Nat}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (ResetReuseEntryHeldCells directContext frame held masked indices size token flag cells)
        next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom
      (ResetReuseEntryHeldCells directContext frame held masked indices size token flag cells)
      (.let declaration next) root clightTail :=
  LocatedEntryRelation.countedProjectionLetRecursive certificate composites_eq functionNames
    compatibility valueShape objectType
    (fun holds _ _ => holds.writeFresh fresh maskedFresh tokenFresh flagFresh)
    nextRecursive

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**A field projection before the reuse switch of a reset block.** A `let y := oproj[i] m` at an
object type extends a counted simulation of its continuation `next` from `headroom` at
`ResetReuseEntryHeld` of the owned locals `held` to one of the `let` at the same fact, with the
same frame, masked locals, indices, size, token and flag, at the same result relation, execution
continuation, lexical root `root` and Clight tail `clightTail`, for every program, runtime,
primitives, context, frame, list of locals, list of indices and headroom, when `y` has a name that
none of `held`, `masked`, `token` and `flag` has. It is `countedProjectionLetRecursive`: the `let`
keeps the heap and writes `y` (`ResetReuseEntryHeld.writeFresh`); `y` is not owned until an `inc`.
It is the case of no open enclosing cell of
`LocatedEntryRelation.countedHeldProjectionCellsRecursive`.
-/
theorem LocatedEntryRelation.countedHeldProjectionRecursive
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {declaration : LetDecl .impure} {next : Code .impure} {index : Nat} {objectId : FVarId}
    (valueShape : declaration.value = .oproj index objectId)
    (objectType : Direct.isObjectType declaration.type = true)
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId}
    (fresh : ∀ other ∈ held, other.name ≠ declaration.fvarId.name)
    (maskedFresh : ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
    (tokenFresh : token.name ≠ declaration.fvarId.name)
    (flagFresh : flag.name ≠ declaration.fvarId.name)
    {headroom : Nat}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (ResetReuseEntryHeld directContext frame held masked indices size token flag) next root
        clightTail) :
    CountedLocatedRecursiveWith program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom
      (ResetReuseEntryHeld directContext frame held masked indices size token flag)
      (.let declaration next) root clightTail := by
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  refine LocatedEntryRelation.countedHeldProjectionCellsRecursive (cells := []) certificate
    composites_eq functionNames compatibility valueShape objectType fresh maskedFresh tokenFresh
    flagFresh ?_ valid avoids below unreserved located counts holds
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  exact nextRecursive valid avoids below unreserved located counts holds

/-- The call `let`s and boxed scalar `let`s of `ResetBodyReady … signatures held lets held' cost`
followed by a reuse switch `inner` that is no `return` are code of `ResetHeldReady` with no
release, from `held` to `held'` at the cost `cost`, when no `let` binds the name of `token`,
`flag` or a masked local (`namesFresh`), for every list of `let`s, of owned locals and of masked
locals. -/
theorem ResetBodyReady.toHeld
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {token flag : FVarId} {masked : List FVarId} {inner : Code .impure}
    {held held' : List FVarId} {lets : List (LetDecl .impure)} {cost : Nat}
    (innerShape : ∀ resultId, inner ≠ .return resultId)
    (calls :
      ResetBodyReady certified program runtime directContext caller signatures held lets held'
        cost)
    (namesFresh :
      ∀ declaration ∈ lets, token.name ≠ declaration.fvarId.name ∧
        flag.name ≠ declaration.fvarId.name ∧
        ∀ other ∈ masked, other.name ≠ declaration.fvarId.name) :
    ResetHeldReady certified program runtime primitives directContext caller signatures token flag
      masked inner [] held (lets.foldr (fun declaration code => .let declaration code) inner) held'
      cost := by
  induction calls with
  | nil => exact .done
  | @call held consumed kept held' declaration lets signature ids cost callLet signature_eq
      arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder fresh resultBoxed _
      restHeld =>
      obtain ⟨tokenFresh, flagFresh, maskedFresh⟩ := namesFresh declaration List.mem_cons_self
      have notTail : Direct.isTailCall directContext
          (.let declaration (lets.foldr (fun declaration code => .let declaration code) inner)) =
            false := by
        cases lets with
        | nil => cases inner <;> first | rfl | exact absurd rfl (innerShape _)
        | cons => rfl
      exact .call callLet signature_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds
        reorder fresh resultBoxed notTail tokenFresh flagFresh maskedFresh
        (restHeld fun other member => namesFresh other (List.mem_cons_of_mem _ member))
  | @boxedScalar held held' declaration lets index cost valueShape fit objectType fresh _
      restHeld =>
      obtain ⟨tokenFresh, flagFresh, maskedFresh⟩ := namesFresh declaration List.mem_cons_self
      exact .boxedScalar valueShape fit objectType fresh tokenFresh flagFresh maskedFresh
        (restHeld fun other member => namesFresh other (List.mem_cons_of_mem _ member))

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

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
/-- **An `inc` before the reuse switch of a reset block, with open enclosing cells, keeping a
fact and an entry premise.** `LocatedEntryRelation.countedHeldIncCellsKeptRecursive` with one
further entry premise `extra`, for every `extra` kept by the pair of a source increment and its
count write (`KeepsIncrementZero`, `extraKeeps`): the simulation of `next` under the entry
premises `CountsReady headroom`, `ResetReuseEntryHeldCells` of the owned locals `n` copies of `x`
in front of `held` with `keep`, and `extra` extends to one of the `inc` under
`CountsReady (headroom + n)`, `fact` and `extra`. It is `countedIncRecursiveWith` with
`ResetReuseEntryHeldCells.incrementReach`; the `inc` keeps the reads
(`Increment.preserves_read`) and, as the value of `x` is no reference to an open cell
(`ResetReuseEntryHeldCells.reach_ne_cells`), the objects at the open cells. -/
theorem LocatedEntryRelation.countedHeldIncCellsKeptRecursiveWith
    {objectId : FVarId} {count : Nat} {check : Bool} {next : Code .impure} {headroom : Nat}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId} {cells : List CertiLean.Runtime.Address}
    {fact keep : CertiLean.Runtime.State → Prop}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (small : count ≤ 0x10000)
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    (keepHeap : ∀ {state later : CertiLean.Runtime.State}, keep state →
      (∀ id, later.read id = state.read id) →
      (∀ cell ∈ cells, later.heap cell = state.heap cell) → keep later)
    (entry : ∀ {state : CertiLean.Runtime.State}, fact state →
      (ResetReuseEntryHeldCells directContext frame held masked indices size token flag cells
          state ∧
        HeldReach held objectId state) ∧ keep state)
    (extraKeeps : KeepsIncrementZero extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => ResetReuseEntryHeldCells directContext
            frame (List.replicate count objectId ++ held) masked indices size token flag cells
            sourceState ∧ keep sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.inc objectId count check false next) clightTail root
      (entryPremises :=
        [CountsReady (headroom + count), fun _ sourceState _ => fact sourceState, extra]) :=
  LocatedEntryRelation.countedIncRecursiveWith (certified := certified)
    (nextFact := fun state => ResetReuseEntryHeldCells directContext frame
      (List.replicate count objectId ++ held) masked indices size token flag cells state ∧
        keep state)
    includes checkedProgramInput header directTarget functionNames small
    (fun holds read step fits =>
      ⟨(entry holds).1.1.incrementReach named read step (entry holds).1.2
          (fun address object references _ lookup single => by
            have room := fits address object lookup
            rw [single] at room
            exact room),
        keepHeap (entry holds).2
          (CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ step) (fun other inside => by
            have notCell := (entry holds).1.1.reach_ne_cells named (entry holds).1.2 read other
              inside
            cases step with
            | taggedChecked => rfl
            | heap lookup =>
                exact CertiLean.Runtime.Heap.insert_other _ _ _ _
                  (fun same => notCell (by rw [same])))⟩)
    extraKeeps nextRecursive

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
/-- **An `inc` before the reuse switch of a reset block, with open enclosing cells, keeping a
fact.** A nonpersistent `inc x n` extends a counted simulation of its continuation `next` from
`headroom` at `ResetReuseEntryHeldCells` of the owned locals `n` copies of `x` in front of `held`
and a fact `keep` to one of the `inc` from `headroom + n` at a fact `fact`, with the same frame,
masked locals, indices, size, token, flag and open cells `cells` of the enclosing reset blocks,
each named by a frame value (`named`), at the same result relation, execution continuation,
lexical root `root` and Clight tail `clightTail`, for every program, runtime, primitives, context,
facts `fact` and `keep`, list of cells and headroom, when every state of `fact` is at
`ResetReuseEntryHeldCells` of `held` with `x` of `HeldReach held` and at `keep` (`entry`), and a
step keeping the reads of all locals and the objects at the open cells keeps `keep` (`keepHeap`).
It is `LocatedEntryRelation.countedHeldIncCellsKeptRecursiveWith` at the premise `True`. -/
theorem LocatedEntryRelation.countedHeldIncCellsKeptRecursive
    {objectId : FVarId} {count : Nat} {check : Bool} {next : Code .impure} {headroom : Nat}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId} {cells : List CertiLean.Runtime.Address}
    {fact keep : CertiLean.Runtime.State → Prop}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (small : count ≤ 0x10000)
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    (keepHeap : ∀ {state later : CertiLean.Runtime.State}, keep state →
      (∀ id, later.read id = state.read id) →
      (∀ cell ∈ cells, later.heap cell = state.heap cell) → keep later)
    (entry : ∀ {state : CertiLean.Runtime.State}, fact state →
      (ResetReuseEntryHeldCells directContext frame held masked indices size token flag cells
          state ∧
        HeldReach held objectId state) ∧ keep state)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom
        (fun state => ResetReuseEntryHeldCells directContext frame
          (List.replicate count objectId ++ held) masked indices size token flag cells state ∧
            keep state) next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation (headroom + count) fact
      (.inc objectId count check false next) root clightTail :=
  LocatedRecursiveWith.withTrue_iff.mp
    (LocatedEntryRelation.countedHeldIncCellsKeptRecursiveWith (certified := certified)
      includes checkedProgramInput header directTarget functionNames small named keepHeap entry
      (extra := fun _ _ _ => True) (by unfold KeepsIncrementZero; intros; trivial)
      (LocatedRecursiveWith.withTrue_iff.mpr nextRecursive))

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
/-- **An `inc` before the reuse switch of a reset block, with open enclosing cells.** A
nonpersistent `inc x n` extends a counted simulation of its continuation `next` from `headroom` at
`ResetReuseEntryHeldCells` of the owned locals `n` copies of `x` in front of `held` to one of the
`inc` from `headroom + n` at a fact `fact`, with the same frame, masked locals, indices, size,
token, flag and open cells `cells` of the enclosing reset blocks, each named by a frame value
(`named`), at the same result relation, execution continuation, lexical root `root` and Clight
tail `clightTail`, for every program, runtime, primitives, context, fact, list of cells and
headroom, when every state of `fact` is at `ResetReuseEntryHeldCells` of `held` with `x` of
`HeldReach held` (`entry`). It is `LocatedEntryRelation.countedHeldIncCellsKeptRecursive` at
the fact `True`. -/
theorem LocatedEntryRelation.countedHeldIncCellsRecursive
    {objectId : FVarId} {count : Nat} {check : Bool} {next : Code .impure} {headroom : Nat}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId} {cells : List CertiLean.Runtime.Address}
    {fact : CertiLean.Runtime.State → Prop}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (small : count ≤ 0x10000)
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    (entry : ∀ {state : CertiLean.Runtime.State}, fact state →
      ResetReuseEntryHeldCells directContext frame held masked indices size token flag cells
          state ∧
        HeldReach held objectId state)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom
        (ResetReuseEntryHeldCells directContext frame (List.replicate count objectId ++ held)
          masked indices size token flag cells) next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation (headroom + count) fact
      (.inc objectId count check false next) root clightTail :=
  LocatedEntryRelation.countedHeldIncCellsKeptRecursive (certified := certified)
    (keep := fun _ => True) includes checkedProgramInput header directTarget functionNames small
    named (fun _ _ _ => trivial) (fun holds => ⟨entry holds, trivial⟩)
    (by
      intro valid avoids below unreserved _ _ _ _ _ located counts holds
      exact nextRecursive valid avoids below unreserved located counts holds.1)

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
/-- **An `inc` before the reuse switch of a reset block.** A nonpersistent `inc x n` extends a
counted simulation of its continuation `next` from `headroom` at `ResetReuseEntryHeld` of the
owned locals `n` copies of `x` in front of `held` to one of the `inc` from `headroom + n` at a fact
`fact`, with the same frame, masked locals, indices, size, token and flag, at the same result
relation, execution continuation, lexical root `root` and Clight tail `clightTail`, for every
program, runtime, primitives, context, fact and headroom, when every state of `fact` is at
`ResetReuseEntryHeld` of `held` with `x` of `HeldReach held` (`entry`). It is the
case of no open enclosing cell of `LocatedEntryRelation.countedHeldIncCellsRecursive`. -/
theorem LocatedEntryRelation.countedHeldIncRecursive
    {objectId : FVarId} {count : Nat} {check : Bool} {next : Code .impure} {headroom : Nat}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId} {fact : CertiLean.Runtime.State → Prop}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (small : count ≤ 0x10000)
    (entry : ∀ {state : CertiLean.Runtime.State}, fact state →
      ResetReuseEntryHeld directContext frame held masked indices size token flag state ∧
        HeldReach held objectId state)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom
        (ResetReuseEntryHeld directContext frame (List.replicate count objectId ++ held) masked
          indices size token flag) next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation (headroom + count) fact
      (.inc objectId count check false next) root clightTail :=
  LocatedEntryRelation.countedHeldIncCellsRecursive (certified := certified) (cells := [])
    includes checkedProgramInput header directTarget functionNames small
    (fun _ member => absurd member List.not_mem_nil)
    entry
    (by
      intro valid avoids below unreserved _ _ _ _ _ located counts holds
      exact nextRecursive valid avoids below unreserved located counts holds)

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
/-- **A field projection and its `inc` before the reuse switch of a reset block, with open
enclosing cells, keeping a fact and an entry premise.** A `let y := oproj[i] m` at an object
type of an owned local `m`
of `held`, followed by a nonpersistent `inc y n`, extends a counted simulation of the continuation
`next` from `headroom` at `ResetReuseEntryHeldCells` of the owned locals `n` copies of `y` in front
of `held` and a fact `keep` to one of the `let` from `headroom + n` at `ResetReuseEntryHeldCells`
of `held` and `keep`, with the same frame, masked locals, indices, size, token, flag and open cells
`cells`, at the same result relation, execution continuation, lexical root `root` and Clight tail
`clightTail`, for every program, runtime, primitives, context, frame, list of locals, list of
indices, list of cells, fact `keep`, list of locals `guarded` and headroom, when `y` has a name
that none of `held`, `masked`, `token`, `flag` and `guarded` has, a value of the frame names every
open cell (`named`), a write of a local whose name no local of `guarded` has keeps `keep`
(`keepWrite`) and so does a step keeping the reads of all locals and the objects at the open cells
(`keepHeap`). The projection keeps `ResetReuseEntryHeldCells`
(`ResetReuseEntryHeldCells.writeFresh`) and `y` reads a field of the constructor object of `m`
(`HeldReach`), so the `inc` is `LocatedEntryRelation.countedHeldIncCellsKeptRecursiveWith`. The
further entry premise `extra` is kept by the projection call with the assignment of its result
(`KeepsLetAssign`, `extraLetAssign`) and by the increment (`KeepsIncrementZero`, `extraKeeps`). -/
theorem LocatedEntryRelation.countedHeldProjectionIncCellsKeptRecursiveWith
    {cells : List CertiLean.Runtime.Address} {keep : CertiLean.Runtime.State → Prop}
    {guarded : List FVarId}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {declaration : LetDecl .impure} {next : Code .impure} {index : Nat} {holder : FVarId}
    {count : Nat} {check : Bool}
    (valueShape : declaration.value = .oproj index holder)
    (objectType : Direct.isObjectType declaration.type = true)
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId}
    (member : holder ∈ held)
    (fresh : ∀ other ∈ held, other.name ≠ declaration.fvarId.name)
    (maskedFresh : ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
    (tokenFresh : token.name ≠ declaration.fvarId.name)
    (flagFresh : flag.name ≠ declaration.fvarId.name)
    (small : count ≤ 0x10000)
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    (guardedFresh : ∀ other ∈ guarded, other.name ≠ declaration.fvarId.name)
    (keepWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, keep state →
      (∀ other ∈ guarded, other.name ≠ localId.name) → keep (state.write localId value))
    (keepHeap : ∀ {state later : CertiLean.Runtime.State}, keep state →
      (∀ id, later.read id = state.read id) →
      (∀ cell ∈ cells, later.heap cell = state.heap cell) → keep later)
    (extraLetAssign : KeepsLetAssign extra) (extraKeeps : KeepsIncrementZero extra)
    {headroom : Nat} {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ state _ => ResetReuseEntryHeldCells directContext frame
            (List.replicate count declaration.fvarId ++ held) masked indices size token flag
            cells state ∧ keep state, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation
      (.let declaration (.inc declaration.fvarId count check false next)) clightTail root
      (entryPremises :=
        [CountsReady (headroom + count), fun _ state _ => ResetReuseEntryHeldCells directContext
          frame held masked indices size token flag cells state ∧ keep state, extra]) :=
  LocatedEntryRelation.countedProjectionLetRecursiveWith certificate composites_eq functionNames
    compatibility valueShape objectType
    (nextFact := fun state =>
      (ResetReuseEntryHeldCells directContext frame held masked indices size token flag cells
          state ∧
        HeldReach held declaration.fvarId state) ∧ keep state)
    (by
      intro source object result holds holderRead projection
      refine ⟨⟨holds.1.writeFresh fresh maskedFresh tokenFresh flagFresh, ?_⟩,
        keepWrite holds.2 guardedFresh⟩
      rcases projection with ⟨hlookup, hpayload, hfield⟩
      exact Or.inr ⟨holder, member, _, _, _, _,
        (CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ (fresh holder member)).trans
          holderRead,
        hlookup, by rw [hpayload] <;> rfl,
        by rw [CertiLean.Runtime.State.read_write, ite_eq_left rfl], List.mem_of_getElem? hfield⟩)
    (fun _ outcome preservation held =>
      extraLetAssign outcome.initialRelation.runtime outcome.finalRelation.runtime rfl
        outcome.allocationExtension preservation outcome.destinationLookup outcome.assignment
        held)
    (LocatedEntryRelation.countedHeldIncCellsKeptRecursiveWith (certified := certified)
      includes checkedProgramInput header directTarget functionNames small named keepHeap
      (fun holds => holds) extraKeeps nextRecursive)

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
/-- **A field projection and its `inc` before the reuse switch of a reset block, with open
enclosing cells, keeping a fact.** A `let y := oproj[i] m` at an object type of an owned local `m`
of `held`, followed by a nonpersistent `inc y n`, extends a counted simulation of the continuation
`next` from `headroom` at `ResetReuseEntryHeldCells` of the owned locals `n` copies of `y` in front
of `held` and a fact `keep` to one of the `let` from `headroom + n` at `ResetReuseEntryHeldCells`
of `held` and `keep`, under the premises of
`LocatedEntryRelation.countedHeldProjectionIncCellsKeptRecursiveWith` other than those on `extra`.
It is that theorem at the premise `True`. -/
theorem LocatedEntryRelation.countedHeldProjectionIncCellsKeptRecursive
    {cells : List CertiLean.Runtime.Address} {keep : CertiLean.Runtime.State → Prop}
    {guarded : List FVarId}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {declaration : LetDecl .impure} {next : Code .impure} {index : Nat} {holder : FVarId}
    {count : Nat} {check : Bool}
    (valueShape : declaration.value = .oproj index holder)
    (objectType : Direct.isObjectType declaration.type = true)
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId}
    (member : holder ∈ held)
    (fresh : ∀ other ∈ held, other.name ≠ declaration.fvarId.name)
    (maskedFresh : ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
    (tokenFresh : token.name ≠ declaration.fvarId.name)
    (flagFresh : flag.name ≠ declaration.fvarId.name)
    (small : count ≤ 0x10000)
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    (guardedFresh : ∀ other ∈ guarded, other.name ≠ declaration.fvarId.name)
    (keepWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, keep state →
      (∀ other ∈ guarded, other.name ≠ localId.name) → keep (state.write localId value))
    (keepHeap : ∀ {state later : CertiLean.Runtime.State}, keep state →
      (∀ id, later.read id = state.read id) →
      (∀ cell ∈ cells, later.heap cell = state.heap cell) → keep later)
    {headroom : Nat} {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (fun state => ResetReuseEntryHeldCells directContext frame
          (List.replicate count declaration.fvarId ++ held) masked indices size token flag cells
            state ∧ keep state)
        next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation (headroom + count)
      (fun state => ResetReuseEntryHeldCells directContext frame held masked indices size token
        flag cells state ∧ keep state)
      (.let declaration (.inc declaration.fvarId count check false next)) root clightTail :=
  LocatedRecursiveWith.withTrue_iff.mp
    (LocatedEntryRelation.countedHeldProjectionIncCellsKeptRecursiveWith (certified := certified)
      includes checkedProgramInput header directTarget certificate composites_eq functionNames
      compatibility valueShape objectType member fresh maskedFresh tokenFresh flagFresh small
      named guardedFresh keepWrite keepHeap (extra := fun _ _ _ => True)
      (by unfold KeepsLetAssign; intros; trivial)
      (by unfold KeepsIncrementZero; intros; trivial)
      (LocatedRecursiveWith.withTrue_iff.mpr nextRecursive))

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
/-- **A field projection and its `inc` before the reuse switch of a reset block, with open
enclosing cells.** A `let y := oproj[i] m` at an object type of an owned local `m` of `held`,
followed by a nonpersistent `inc y n`, extends a counted simulation of the continuation `next` from
`headroom` at `ResetReuseEntryHeldCells` of the owned locals `n` copies of `y` in front of `held` to
one of the `let` from `headroom + n` at `ResetReuseEntryHeldCells` of `held`, with the same frame,
masked locals, indices, size, token, flag and open cells `cells`, at the same result relation,
execution continuation, lexical root `root` and Clight tail `clightTail`, for every program,
runtime, primitives, context, frame, list of locals, list of indices, list of cells and headroom,
when `y` has a name that none of `held`, `masked`, `token` and `flag` has and a value of the frame
names every open cell (`named`). The projection keeps `ResetReuseEntryHeldCells`
(`ResetReuseEntryHeldCells.writeFresh`) and `y` reads a field of the constructor object of `m`
(`HeldReach`), so the `inc` is `LocatedEntryRelation.countedHeldIncCellsRecursive`. It is
`LocatedEntryRelation.countedHeldProjectionIncCellsKeptRecursive` at the fact `True`. -/
theorem LocatedEntryRelation.countedHeldProjectionIncCellsRecursive
    {cells : List CertiLean.Runtime.Address}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {declaration : LetDecl .impure} {next : Code .impure} {index : Nat} {holder : FVarId}
    {count : Nat} {check : Bool}
    (valueShape : declaration.value = .oproj index holder)
    (objectType : Direct.isObjectType declaration.type = true)
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId}
    (member : holder ∈ held)
    (fresh : ∀ other ∈ held, other.name ≠ declaration.fvarId.name)
    (maskedFresh : ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
    (tokenFresh : token.name ≠ declaration.fvarId.name)
    (flagFresh : flag.name ≠ declaration.fvarId.name)
    (small : count ≤ 0x10000)
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    {headroom : Nat} {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (ResetReuseEntryHeldCells directContext frame
          (List.replicate count declaration.fvarId ++ held) masked indices size token flag cells)
        next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation (headroom + count)
      (ResetReuseEntryHeldCells directContext frame held masked indices size token flag cells)
      (.let declaration (.inc declaration.fvarId count check false next)) root clightTail := by
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  refine LocatedEntryRelation.countedHeldProjectionIncCellsKeptRecursive (keep := fun _ => True)
    (guarded := []) includes checkedProgramInput header directTarget certificate composites_eq
    functionNames compatibility valueShape objectType member fresh maskedFresh tokenFresh
    flagFresh small named (fun _ member => absurd member List.not_mem_nil) (fun _ _ => trivial)
    (fun _ _ _ => trivial) ?_ valid avoids below unreserved located counts ⟨holds, trivial⟩
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  exact nextRecursive valid avoids below unreserved located counts holds.1

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
/-- **A field projection and its `inc` before the reuse switch of a reset block.** A
`let y := oproj[i] m` at an object type of an owned local `m` of `held`, followed by a
nonpersistent `inc y n`, extends a counted simulation of the continuation `next` from `headroom`
at `ResetReuseEntryHeld` of the owned locals `n` copies of `y` in front of `held` to one of the
`let` from `headroom + n` at `ResetReuseEntryHeld` of `held`, with the same frame, masked locals,
indices, size, token and flag, at the same result relation, execution continuation, lexical root
`root` and Clight tail `clightTail`, for every program, runtime, primitives, context, frame, list
of locals, list of indices and headroom, when `y` has a name that none of `held`, `masked`, `token`
and `flag` has. The projection keeps `ResetReuseEntryHeld` (`ResetReuseEntryHeld.writeFresh`) and
`y` reads a field of the constructor object of `m` (`HeldReach`), so the `inc` is
`LocatedEntryRelation.countedHeldIncRecursive`. It is the case of no open enclosing cell of
`LocatedEntryRelation.countedHeldProjectionIncCellsRecursive`. -/
theorem LocatedEntryRelation.countedHeldProjectionIncRecursive
    (includes : RefCountRuntimeLayer.Includes runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {declaration : LetDecl .impure} {next : Code .impure} {index : Nat} {holder : FVarId}
    {count : Nat} {check : Bool}
    (valueShape : declaration.value = .oproj index holder)
    (objectType : Direct.isObjectType declaration.type = true)
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId}
    (member : holder ∈ held)
    (fresh : ∀ other ∈ held, other.name ≠ declaration.fvarId.name)
    (maskedFresh : ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
    (tokenFresh : token.name ≠ declaration.fvarId.name)
    (flagFresh : flag.name ≠ declaration.fvarId.name)
    (small : count ≤ 0x10000)
    {headroom : Nat} {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (ResetReuseEntryHeld directContext frame (List.replicate count declaration.fvarId ++ held)
          masked indices size token flag) next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation (headroom + count)
      (ResetReuseEntryHeld directContext frame held masked indices size token flag)
      (.let declaration (.inc declaration.fvarId count check false next)) root clightTail := by
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  refine LocatedEntryRelation.countedHeldProjectionIncCellsRecursive (cells := []) includes
    checkedProgramInput header directTarget certificate composites_eq functionNames compatibility
    valueShape objectType member fresh maskedFresh tokenFresh flagFresh small
    (fun _ inCells => absurd inCells List.not_mem_nil) ?_ valid avoids below unreserved located
    counts holds
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  exact nextRecursive valid avoids below unreserved located counts holds

/-- A counted simulation at `fact` and the counts of no local is one at `fact`. -/
theorem CountedLocatedRecursiveWith.of_countedNil {headroom : Nat}
    {fact : CertiLean.Runtime.State → Prop} {code : Code .impure}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (recursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (fun state => fact state ∧ ∀ id ∈ ([] : List FVarId), state.CountedAt id) code root
        clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact code root clightTail :=
  CountedLocatedRecursiveWith.of_exists (index := Unit)
    (facts := fun _ state => fact state ∧ ∀ id ∈ ([] : List FVarId), state.CountedAt id)
    (fun _ holds => ⟨(), holds, fun _ member => absurd member List.not_mem_nil⟩) fun _ => recursive

/--
**A `Nat` literal `let` before the reuse switch of a reset block, with open enclosing cells,
keeping a fact and an entry premise.** A
`let y := n` of a `Nat` literal below `UInt32.size` at an object type extends a counted
simulation of its continuation `next` from `headroom` at `ResetReuseEntryHeldCells` of the owned
locals `y :: held` and a fact `keep` to one of the `let` from `headroom` at
`ResetReuseEntryHeldCells` of `held` and `keep`,
with the same frame, masked locals, indices, size, token, flag and open cells `cells`, at the same
result relation, execution continuation, lexical root `root` and Clight tail `clightTail`, for
every program, runtime, primitives, context, frame, list of locals, list of indices, list of cells
and headroom, when `y` has a name that none of `held`, `masked`, `token`, `flag` and the locals
`guarded` has and a write of a local whose name no local of `guarded` has keeps `keep`
(`keepWrite`), and for every entry premise `extra` that the target step of every
`NaturalLetEdge` from a located entry of the `let` keeps (`extraTransport`). It is
`countedNaturalLetRecursiveWith`: the `let` keeps the state and binds the tagged value of `n`
(`naturalImmediateSourceResult`, as `n < 2 ^ 63`), which is no heap reference and no unboxed
scalar (`ResetReuseEntryHeldCells.writeOwned`).
-/
theorem LocatedEntryRelation.countedHeldNaturalCellsKeptRecursiveWith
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure} {next : Code .impure} {literal : Nat}
    (valueShape : declaration.value = .lit (.nat literal))
    (range : literal < UInt32.size)
    (objectType : Direct.isObjectType declaration.type = true)
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId} {cells : List CertiLean.Runtime.Address}
    (fresh : ∀ other ∈ held, other.name ≠ declaration.fvarId.name)
    (maskedFresh : ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
    (tokenFresh : token.name ≠ declaration.fvarId.name)
    (flagFresh : flag.name ≠ declaration.fvarId.name)
    {keep : CertiLean.Runtime.State → Prop} {guarded : List FVarId}
    (guardedFresh : ∀ other ∈ guarded, other.name ≠ declaration.fvarId.name)
    (keepWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, keep state →
      (∀ other ∈ guarded, other.name ≠ localId.name) → keep (state.write localId value))
    {headroom : Nat}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (extraTransport :
      ∀ {loweringState : ToClight.State}
        {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {allocation : BlockAllocation} {targetMemory : Memory.State}
        {sourceState : CertiLean.Runtime.State},
        LocatedEntryRelation program runtime projectionIds directContext lowered.function
            lowered.stringTable functionContinuation loweringState targetLocals targetTemps
            allocation targetMemory sourceJoins sourceState (.let declaration next) clightTail
            root →
          ∀ edge : NaturalLetEdge program runtime primitives literalHeader projectionIds
              directContext lowered.function lowered.stringTable functionContinuation
              executionContinuation loweringState targetLocals targetTemps allocation
              targetMemory sourceJoins sourceState declaration next literal clightTail root,
            extra allocation sourceState targetMemory →
              extra edge.execution.targetExecution.laterAllocation
                (sourceState.write declaration.fvarId (.tagged literal))
                edge.execution.targetExecution.finalMemory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ state _ => ResetReuseEntryHeldCells directContext frame
            (declaration.fvarId :: held) masked indices size token flag cells state ∧ keep state,
            extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next) clightTail
      root
      (entryPremises :=
        [CountsReady headroom, fun _ state _ => ResetReuseEntryHeldCells directContext frame held
          masked indices size token flag cells state ∧ keep state, extra]) :=
  LocatedEntryRelation.countedNaturalLetRecursiveWith (certified := certified) environment
    literalHeader literalRefinement valueShape range objectType
    (fun holds evaluation => by
      have small : literal < CertiLean.Runtime.smallNatBound RuntimeLimits.lean64 := by
        rw [CertiLean.Runtime.smallNatBound_lean64]
        have fit32 : literal < 2 ^ 32 := range
        omega
      rw [valueShape] at evaluation
      obtain ⟨stateEq, rfl⟩ := naturalImmediateSourceResult literalRefinement small evaluation
      rw [stateEq]
      exact ⟨holds.1.writeOwned fresh maskedFresh tokenFresh flagFresh (by nofun)
        (fun same _ => by cases same), keepWrite holds.2 guardedFresh⟩)
    extraTransport nextRecursive

/--
**A `Nat` literal `let` before the reuse switch of a reset block, with open enclosing cells,
keeping a fact.** A `let y := n` of a `Nat` literal below `UInt32.size` at an object type extends
a counted simulation of its continuation `next` from `headroom` at `ResetReuseEntryHeldCells` of
the owned locals `y :: held` and a fact `keep` to one of the `let` from `headroom` at
`ResetReuseEntryHeldCells` of `held` and `keep`, when `y` has a name that none of `held`, `masked`,
`token`, `flag` and the locals `guarded` has and a write of a local whose name no local of
`guarded` has keeps `keep` (`keepWrite`). It is
`LocatedEntryRelation.countedHeldNaturalCellsKeptRecursiveWith` at the premise `True`.
-/
theorem LocatedEntryRelation.countedHeldNaturalCellsKeptRecursive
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure} {next : Code .impure} {literal : Nat}
    (valueShape : declaration.value = .lit (.nat literal))
    (range : literal < UInt32.size)
    (objectType : Direct.isObjectType declaration.type = true)
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId} {cells : List CertiLean.Runtime.Address}
    (fresh : ∀ other ∈ held, other.name ≠ declaration.fvarId.name)
    (maskedFresh : ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
    (tokenFresh : token.name ≠ declaration.fvarId.name)
    (flagFresh : flag.name ≠ declaration.fvarId.name)
    {keep : CertiLean.Runtime.State → Prop} {guarded : List FVarId}
    (guardedFresh : ∀ other ∈ guarded, other.name ≠ declaration.fvarId.name)
    (keepWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, keep state →
      (∀ other ∈ guarded, other.name ≠ localId.name) → keep (state.write localId value))
    {headroom : Nat}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (fun state => ResetReuseEntryHeldCells directContext frame (declaration.fvarId :: held)
          masked indices size token flag cells state ∧ keep state) next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom
      (fun state => ResetReuseEntryHeldCells directContext frame held masked indices size token
        flag cells state ∧ keep state)
      (.let declaration next) root clightTail :=
  LocatedRecursiveWith.withTrue_iff.mp
    (LocatedEntryRelation.countedHeldNaturalCellsKeptRecursiveWith (certified := certified)
      environment literalHeader literalRefinement valueShape range objectType fresh maskedFresh
      tokenFresh flagFresh guardedFresh keepWrite (extra := fun _ _ _ => True)
      (fun _ _ _ => trivial) (LocatedRecursiveWith.withTrue_iff.mpr nextRecursive))

/--
**A `Nat` literal `let` before the reuse switch of a reset block, with open enclosing cells.** A
`let y := n` of a `Nat` literal below `UInt32.size` at an object type extends a counted
simulation of its continuation `next` from `headroom` at `ResetReuseEntryHeldCells` of the owned
locals `y :: held` to one of the `let` from `headroom` at `ResetReuseEntryHeldCells` of `held`,
with the same frame, masked locals, indices, size, token, flag and open cells `cells`, at the same
result relation, execution continuation, lexical root `root` and Clight tail `clightTail`, for
every program, runtime, primitives, context, frame, list of locals, list of indices, list of cells
and headroom, when `y` has a name that none of `held`, `masked`, `token` and `flag` has. It is
`countedNaturalLetRecursive`: the `let` keeps the state and binds the tagged value of `n`
(`naturalImmediateSourceResult`, as `n < 2 ^ 63`), which is no heap reference and no unboxed
scalar (`ResetReuseEntryHeldCells.writeOwned`). It is
`LocatedEntryRelation.countedHeldNaturalCellsKeptRecursive` at the fact `True`.
-/
theorem LocatedEntryRelation.countedHeldNaturalCellsRecursive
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure} {next : Code .impure} {literal : Nat}
    (valueShape : declaration.value = .lit (.nat literal))
    (range : literal < UInt32.size)
    (objectType : Direct.isObjectType declaration.type = true)
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId} {cells : List CertiLean.Runtime.Address}
    (fresh : ∀ other ∈ held, other.name ≠ declaration.fvarId.name)
    (maskedFresh : ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
    (tokenFresh : token.name ≠ declaration.fvarId.name)
    (flagFresh : flag.name ≠ declaration.fvarId.name)
    {headroom : Nat}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (ResetReuseEntryHeldCells directContext frame (declaration.fvarId :: held) masked indices
          size token flag cells) next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom
      (ResetReuseEntryHeldCells directContext frame held masked indices size token flag cells)
      (.let declaration next) root clightTail := by
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  refine LocatedEntryRelation.countedHeldNaturalCellsKeptRecursive (keep := fun _ => True)
    (guarded := []) environment literalHeader literalRefinement valueShape range objectType fresh
    maskedFresh tokenFresh flagFresh (fun _ member => absurd member List.not_mem_nil)
    (fun _ _ => trivial) ?_ valid avoids below unreserved located counts ⟨holds, trivial⟩
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  exact nextRecursive valid avoids below unreserved located counts holds.1

/-- A constructor `let` with a runtime field changes no read of a local and no object at an open
reuse cell of `ResetReuseEntryHeldCells`, and its value is the next address, for every context,
frame, lists of locals and indices, size, token, flag, list of cells, declaration and evaluation:
`ResetCellsFact.constructorAway` on either arm. -/
theorem ResetReuseEntryHeldCells.constructorAway {primitives : Runtime.Primitives}
    {context : Direct.Context} {frame : List CertiLean.Runtime.Value} {held masked : List FVarId}
    {indices : List Nat} {size : Nat} {token flag : FVarId}
    {cells : List CertiLean.Runtime.Address} {declaration : LetDecl .impure} {info : CtorInfo}
    {arguments : Array (Arg .impure)} {state evaluatedState : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value}
    (entry :
      ResetReuseEntryHeldCells context frame held masked indices size token flag cells state)
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    (∀ id, evaluatedState.read id = state.read id) ∧
      (∀ cell ∈ cells, evaluatedState.heap cell = state.heap cell) ∧
        value = .heap state.next := by
  rcases entry with ⟨_, _, _, holds, -⟩ | ⟨_, holds, -⟩
  · obtain ⟨reads, heaps, valueEq⟩ := holds.constructorAway valueShape reference evaluation
    exact ⟨reads, fun cell member => heaps cell (List.mem_cons_of_mem _ member), valueEq⟩
  · exact holds.constructorAway valueShape reference evaluation

end CertiLean.CompCert.V318.Concrete.Runtime

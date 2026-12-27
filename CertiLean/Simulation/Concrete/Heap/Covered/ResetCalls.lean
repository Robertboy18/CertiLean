/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Cell.Entry
public import CertiLean.Simulation.Concrete.Heap.Covered.ResetEntry
public import CertiLean.Simulation.Concrete.Heap.Covered.Run

/-!
# The entry fact of a reuse join point after call `let`s

In the body `let y := g x; jp reusejp z := body; cases f ...` of a `resetjp` join point, the call
`let`s run between the entry of the reset block and its reuse switch, and a call may consume a
local that holds a field of the reset cell. The fact at the reuse switch then keeps the reads of
the field locals `masked` but owns another list of locals (`ResetReuseEntryHeld`).

* `ResetCallsReady`: the call `let`s before the reuse switch, each with the premises of the `call`
  constructor of `CoveredRunReady` on the owned locals before it.
* `ResetCellFact.away`: on the fast arm no owned local but the token and no frame value is the
  reuse cell.
* `ResetCellFact.call`: a call beside the reuse cell keeps the fast-arm fact
  (`CallContractAround`).
* `ResetCellFact.arguments`: the arguments of a call on owned locals at the fast-arm fact.
* `ResetReuseEntryHeld.call`: a call keeps `ResetReuseEntryHeld` on both arms.
* `ResetReuseEntryHeld.writeOwned`: writing a fresh owned local that holds no heap reference
  keeps `ResetReuseEntryHeld` on both arms, the case of no open cell of
  `ResetReuseEntryHeldCells.writeOwned` (Simulation/Concrete/Heap/Covered/Reuse.lean).
* `LocatedEntryRelation.countedHeldBoxedScalarRecursive`: a boxed scalar `let` (`lean_box(index)`)
  extends a counted simulation of the code after it at `ResetReuseEntryHeld`.
* `LocatedEntryRelation.countedResetCallsRecursive`: the call `let`s extend a counted simulation
  of the code after them at `ResetReuseEntryHeld`.
* `JumpStructuralEnvironment.countedCoveredResetCallsJoinRecursive`: the whole reset block whose
  body is constructor and literal `let`s, then call `let`s and boxed scalar `let`s in any order
  (`ResetBodyReady`), then the reuse block, has a counted simulation from the headroom
  `headroom + cost + masked.length` at the entry fact of the reset switch, when the body of
  `reusejp` has one at `CoveredFact frame (z :: rest)` from `headroom`.

It holds for every program, runtime, context, frame, list of locals, list of indices, size, token,
flag, call relation, cell and state.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/-- `ResetCallsReady … caller signatures held lets held' cost`:
the call `let`s `lets` of a reset block before its reuse switch, from the owned locals `held` to the
owned locals `held'`, at the summed callee cost `cost`. Each is a call `let y := f ids` of a counted
declaration `f` of `signatures` on owned locals `ids`, with the premises of `CoveredRunReady.call`
but `notTail` (a call before a jump is not a tail call); after it the owned locals are `y` and the
locals `kept` that it does not consume. -/
inductive ResetCallsReady {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface) (directContext : Direct.Context)
    (caller : Clight.Function)
    (signatures : Name → Option (CountedSignature certified program runtime)) :
    List FVarId → List (LetDecl .impure) → List FVarId → Nat → Prop where
  /-- No call `let`. -/
  | nil {held : List FVarId} :
      ResetCallsReady certified program runtime directContext caller signatures held [] held 0
  /-- A call `let` on owned locals before the others. -/
  | call {held consumed kept held' : List FVarId} {declaration : LetDecl .impure}
      {lets : List (LetDecl .impure)} {signature : CountedSignature certified program runtime}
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
      (rest :
        ResetCallsReady certified program runtime directContext caller signatures
          (declaration.fvarId :: kept) lets held' cost) :
      ResetCallsReady certified program runtime directContext caller signatures held
        (declaration :: lets) held' (signature.cost + cost)

/-- On the fast arm, no owned local but the token and no frame value is `.heap cell`, for every
frame, list of owned locals, token, cell and state: `ResetCellsFact.away` at `[cell]`. -/
theorem ResetCellFact.away {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {token : FVarId} {cell : CertiLean.Runtime.Address} {state : CertiLean.Runtime.State}
    (holds : ResetCellFact frame (token :: owned) cell [] state)
    (tokenRead : state.read token = some (.heap cell)) :
    ∀ value ∈ owned.filterMap state.read ++ frame, value ≠ .heap cell :=
  ResetCellsFact.away (holds := holds) tokenRead

/-- **A call on the fast arm keeps the fast-arm fact.** On the fast arm at the reuse cell `cell`
with the owned locals `token :: held`, a call of `callee` on arguments other than `.heap cell`
whose owned arguments are the values of the locals `consumed`, with `held` the locals `consumed`
and `kept` up to order, under the contract of the calls beside the cell
(`CallContractAround`), at the borrow flags `flags` and the cost `cost` of `callee`, ends, with
the result written to `resultId`, on the fast arm with the owned locals
`token :: resultId :: kept`, with room for `headroom` increments, the same local reads, the same
object at `cell` and a result that is no unboxed scalar when `objects` says so, for every call
relation, signature, frame, cell, list of locals, arguments, states and headroom with
`1 + (headroom + cost) < 2 ^ 31`. -/
theorem ResetCellFact.call {signature : Name → Option (List Bool × Nat)}
    {objects : Name → List Bool × Bool}
    {call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {callee : Name} {flags : List Bool} {cost headroom : Nat} {token resultId : FVarId}
    {held consumed kept : List FVarId} {frame arguments : List CertiLean.Runtime.Value}
    {cell : CertiLean.Runtime.Address} {state later : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (holds : ResetCellFact frame (token :: held) cell [] state)
    (reorder : held.Perm (consumed ++ kept))
    (contract : CertiLean.Runtime.CallContractAround signature objects call)
    (flags_eq : signature callee = some (flags, cost))
    (fits : CountsFit (headroom + cost) state)
    (owned : CertiLean.Runtime.ownedArguments flags arguments = consumed.filterMap state.read)
    (away : ∀ value ∈ arguments, value ≠ .heap cell)
    (allocated : ∀ address, CertiLean.Runtime.Value.heap address ∈ arguments →
      (state.heap address).isSome)
    (boxedArguments : CertiLean.Runtime.ObjectArgumentsBoxed (objects callee).1 arguments)
    (bounded : 1 + (headroom + cost) < 2 ^ 31)
    (run : call callee arguments state later result)
    (fresh : ∀ other ∈ token :: kept, other.name ≠ resultId.name) :
    ResetCellFact frame (token :: resultId :: kept) cell [] (later.write resultId result) ∧
      CountsFit headroom (later.write resultId result) ∧
      (∀ fvarId, later.read fvarId = state.read fvarId) ∧ later.heap cell = state.heap cell ∧
      ((objects callee).2 = true → ∀ scalar, result ≠ .scalar scalar) := by
  have moved : (token :: held).Perm (consumed ++ token :: kept) :=
    (reorder.cons token).trans List.perm_middle.symm
  have framed := (holds.perm (moved.filterMap _)).toFrame
  rw [List.filterMap_append, List.append_assoc, ← owned] at framed
  obtain ⟨reads, cellKept, -, after, fits', boxedResult⟩ :=
    contract callee flags cost arguments state later result
      ((token :: kept).filterMap state.read ++ frame) headroom cell flags_eq run framed away fits
      allocated boxedArguments bounded
  have same : later.read = state.read := funext reads
  have head : (later.write resultId result).read resultId = some result := by
    rw [CertiLean.Runtime.State.read_write]
    simp
  have values :
      (resultId :: token :: kept).filterMap (later.write resultId result).read ++ frame =
        result :: ((token :: kept).filterMap state.read ++ frame) := by
    rw [List.filterMap_cons, head,
      CertiLean.Source.Ownership.Invariant.filterMap_read_write fresh, same]
    rfl
  have written := after.write (localId := resultId) (value := result)
    (fun _ member => nomatch member)
  have front :
      ResetCellFact frame (resultId :: token :: kept) cell [] (later.write resultId result) := by
    refine ⟨?_, ?_, ResetCellsFact.exclusive written, ?_, written.below, written.cascade,
      ResetCellsFact.present written⟩
    · rw [values]
      exact written.covers
    · rw [values]
      exact written.owners
    · rw [values]
      exact written.live
  exact ⟨front.perm ((List.Perm.swap token resultId kept).filterMap _), fits', reads, cellKept,
    boxedResult⟩

/-- The arguments of a call on owned locals at the fast-arm fact: for a call on the values
`values` of the locals `ids`, all among the owned locals `held`, whose owned arguments are the
locals `consumed`, with `held` the locals `consumed` and `kept` up to order, the owned arguments are
the values of `consumed`, the state is at the fast-arm fact for them in front of the values of
`token :: kept` and the frame, no argument is the reuse cell and every argument is allocated, for
every frame, list of locals, token, cell, list of flags, state and list of arguments. -/
theorem ResetCellFact.arguments {primitives : Runtime.Primitives}
    {frame : List CertiLean.Runtime.Value} {held consumed kept ids : List FVarId}
    {flags : List Bool} {token : FVarId} {cell : CertiLean.Runtime.Address}
    {state : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
    (holds : ResetCellFact frame (token :: held) cell [] state)
    (tokenRead : state.read token = some (.heap cell))
    (consumed_eq : CertiLean.Runtime.ownedArguments flags ids = consumed)
    (ownedIds : ∀ id ∈ ids, id ∈ held)
    (reorder : held.Perm (consumed ++ kept))
    (evaluation :
      EvalArgs (Runtime.model primitives) state (ids.map fun id => (.fvar id : Arg .impure))
        values) :
    CertiLean.Runtime.ownedArguments flags values = consumed.filterMap state.read ∧
      ResetCellFact (CertiLean.Runtime.ownedArguments flags values ++
        ((token :: kept).filterMap state.read ++ frame)) [] cell [] state ∧
      (∀ value ∈ values, value ≠ .heap cell) ∧
      ∀ address, CertiLean.Runtime.Value.heap address ∈ values →
        (state.heap address).isSome := by
  have owned : CertiLean.Runtime.ownedArguments flags values =
      consumed.filterMap state.read :=
    consumed_eq ▸ ownedArguments_of_evalArgs evaluation
  have heldValue : ∀ value ∈ values, value ∈ held.filterMap state.read := by
    intro value member
    obtain ⟨id, idMember, read⟩ := read_of_mem_evalArgs evaluation value member
    exact List.mem_filterMap.2 ⟨id, ownedIds id idMember, read⟩
  have moved : (token :: held).Perm (consumed ++ token :: kept) :=
    (reorder.cons token).trans List.perm_middle.symm
  have framed := (holds.perm (moved.filterMap _)).toFrame
  rw [List.filterMap_append, List.append_assoc, ← owned] at framed
  refine ⟨owned, framed, fun value member =>
    holds.away tokenRead value (List.mem_append_left _ (heldValue value member)), ?_⟩
  intro address member
  refine holds.live address (List.mem_append_left _ ?_)
  rw [List.filterMap_cons_some tokenRead]
  exact List.mem_cons_of_mem _ (heldValue _ member)

section HeldCall

variable {primitives : Runtime.Primitives}
    {context : Direct.Context} {frame : List CertiLean.Runtime.Value}
    {held masked consumed kept : List FVarId} {indices : List Nat} {size : Nat}
    {token flag resultId : FVarId}
    {signature : Name → Option (List Bool × Nat)} {objects : Name → List Bool × Bool}
    {call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {callee : Name} {flags : List Bool} {cost headroom : Nat} {ids : List FVarId}
    {state later : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
    {result : CertiLean.Runtime.Value}
    (holds : ResetReuseEntryHeld context frame held masked indices size token flag state)
    (contract : CertiLean.Runtime.CallContract signature objects call)
    (around : CertiLean.Runtime.CallContractAround signature objects call)
    (flags_eq : signature callee = some (flags, cost))
    (consumed_eq : CertiLean.Runtime.ownedArguments flags ids = consumed)
    (ownedIds : ∀ id ∈ ids, id ∈ held)
    (reorder : held.Perm (consumed ++ kept))
    (fits : CountsFit (headroom + cost) state)
    (evaluation :
      EvalArgs (Runtime.model primitives) state (ids.map fun id => (.fvar id : Arg .impure))
        values)
    (boxedArguments : CertiLean.Runtime.ObjectArgumentsBoxed (objects callee).1 values)
    (bounded : 1 + (headroom + cost) < 2 ^ 31)
    (run : call callee values state later result)
    (resultBoxed : (objects callee).2 = false → ScalarLocal context resultId)
    (fresh : ∀ other ∈ kept, other.name ≠ resultId.name)
    (tokenFresh : token.name ≠ resultId.name) (flagFresh : flag.name ≠ resultId.name)
    (maskedFresh : ∀ other ∈ masked, other.name ≠ resultId.name)

include holds contract around flags_eq consumed_eq ownedIds reorder fits evaluation boxedArguments
    bounded run resultBoxed fresh tokenFresh flagFresh maskedFresh

/-- The call preserves all caller reads before the result local is written, leaves room for
`headroom` increments after the write, and its result is no unboxed scalar when `objects` gives the
callee an object result. -/
theorem ResetReuseEntryHeld.callWithReads :
    ResetReuseEntryHeld context frame (resultId :: kept) masked indices size token flag
      (later.write resultId result) ∧ (∀ id, later.read id = state.read id) ∧
      CountsFit headroom (later.write resultId result) ∧
      ((objects callee).2 = true → ∀ scalar, result ≠ .scalar scalar) := by
  have written : ∀ id : FVarId, id.name ≠ resultId.name →
      (later.write resultId result).read id = later.read id := fun id ne =>
    CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ ne
  rcases holds with ⟨cell, fields, flagRead, cellFact, tokenRead,
      ⟨object, usizeFields, scalarBytes, lookup, payload⟩, maskedReads, nonScalar, length⟩ |
    ⟨flagRead, covered, boxed⟩
  · obtain ⟨owned, -, away, allocated⟩ :=
      ResetCellFact.arguments cellFact tokenRead consumed_eq ownedIds reorder evaluation
    obtain ⟨front, fits', reads, cellKept, boxedResult⟩ :=
      ResetCellFact.call (resultId := resultId) cellFact reorder around flags_eq fits owned away allocated boxedArguments
        bounded run
        (fun other member => by
          rcases List.mem_cons.mp member with rfl | member
          · exact tokenFresh
          · exact fresh other member)
    refine ⟨Or.inl ?_, reads, fits', boxedResult⟩
    refine ⟨cell, fields, (written flag flagFresh).trans ((reads flag).trans flagRead), front,
      (written token tokenFresh).trans ((reads token).trans tokenRead),
      ⟨object, usizeFields, scalarBytes, cellKept.trans lookup, payload⟩, ?_, nonScalar, length⟩
    exact (List.map_congr_left fun other member =>
      (written other (maskedFresh other member)).trans (reads other)).trans maskedReads
  · replace covered := ResetCellsFact.nil_iff.mp covered
    obtain ⟨ownedValues, allocated⟩ :=
      coveredArguments consumed_eq (fun id member => .inl (ownedIds id member)) covered
        evaluation
    obtain ⟨covered', children, cascade, fits', reads, boxedResult⟩ :=
      (covered.1.perm reorder).call_frame contract flags_eq covered.2 fits ownedValues allocated
        boxedArguments bounded run fresh
    refine ⟨Or.inr ?_, reads, fits', boxedResult⟩
    refine ⟨(written flag flagFresh).trans ((reads flag).trans flagRead),
      ResetCellsFact.nil_iff.mpr ⟨covered', children, cascade⟩, ?_⟩
    exact ((boxed.of_read reads).subset fun _ member =>
        reorder.symm.subset (List.mem_append_right _ member)).write
      (by
        intro scalar type isScalar lookup
        cases objectResult : (objects callee).2
        · exact resultBoxed objectResult type lookup
        · exact absurd isScalar (boxedResult objectResult scalar))

end HeldCall

/-- **A call keeps the entry fact of the reuse switch.** A call of `callee` on the values of the
locals `ids`, all owned (`ownedIds`), whose owned arguments are the locals `consumed`, with `held`
the locals `consumed` and `kept` up to order, under `CallContract` and `CallContractAround` at the
borrow flags `flags` and the cost `cost` of `callee`, from room for `headroom + cost`, ends, with
the result written to `resultId`, at `ResetReuseEntryHeld` of the owned locals `resultId :: kept`,
the same masked locals, indices, size, token and flag, for every context, frame, call relation,
list of locals, arguments, states and headroom with `1 + (headroom + cost) < 2 ^ 31`, when no
local of `kept`, `masked`, `token` or `flag` has the name of `resultId` and the result local has no
object type unless the callee returns an object (`resultBoxed`). On the fast arm the call runs
beside the reuse cell (`ResetCellFact.call`, with no argument the cell by `ResetCellFact.away`);
on the slow arm it is the covered call (`OwnedLocalsCovered.call_frame`). -/
theorem ResetReuseEntryHeld.call {primitives : Runtime.Primitives}
    {context : Direct.Context} {frame : List CertiLean.Runtime.Value}
    {held masked consumed kept : List FVarId} {indices : List Nat} {size : Nat}
    {token flag resultId : FVarId}
    {signature : Name → Option (List Bool × Nat)} {objects : Name → List Bool × Bool}
    {call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {callee : Name} {flags : List Bool} {cost headroom : Nat} {ids : List FVarId}
    {state later : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
    {result : CertiLean.Runtime.Value}
    (holds : ResetReuseEntryHeld context frame held masked indices size token flag state)
    (contract : CertiLean.Runtime.CallContract signature objects call)
    (around : CertiLean.Runtime.CallContractAround signature objects call)
    (flags_eq : signature callee = some (flags, cost))
    (consumed_eq : CertiLean.Runtime.ownedArguments flags ids = consumed)
    (ownedIds : ∀ id ∈ ids, id ∈ held)
    (reorder : held.Perm (consumed ++ kept))
    (fits : CountsFit (headroom + cost) state)
    (evaluation :
      EvalArgs (Runtime.model primitives) state (ids.map fun id => (.fvar id : Arg .impure))
        values)
    (boxedArguments : CertiLean.Runtime.ObjectArgumentsBoxed (objects callee).1 values)
    (bounded : 1 + (headroom + cost) < 2 ^ 31)
    (run : call callee values state later result)
    (resultBoxed : (objects callee).2 = false → ScalarLocal context resultId)
    (fresh : ∀ other ∈ kept, other.name ≠ resultId.name)
    (tokenFresh : token.name ≠ resultId.name) (flagFresh : flag.name ≠ resultId.name)
    (maskedFresh : ∀ other ∈ masked, other.name ≠ resultId.name) :
    ResetReuseEntryHeld context frame (resultId :: kept) masked indices size token flag
      (later.write resultId result) :=
  (holds.callWithReads contract around flags_eq consumed_eq ownedIds reorder fits evaluation
    boxedArguments bounded run resultBoxed fresh tokenFresh flagFresh maskedFresh).1

/-- Writing a local whose name none of `held`, `masked`, `token` and `flag` has, with a value that
is no heap reference and no unboxed scalar when the local has an object type (`valueBoxed`), keeps
`ResetReuseEntryHeld` with the local owned in front of `held`, for every context, frame, lists of
locals and indices, size, token, flag, state and value: the case of no open cell of
`ResetReuseEntryHeldCells.writeOwned`. -/
theorem ResetReuseEntryHeld.writeOwned {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag localId : FVarId} {state : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value}
    (holds : ResetReuseEntryHeld context frame held masked indices size token flag state)
    (fresh : ∀ other ∈ held, other.name ≠ localId.name)
    (maskedFresh : ∀ other ∈ masked, other.name ≠ localId.name)
    (tokenFresh : token.name ≠ localId.name) (flagFresh : flag.name ≠ localId.name)
    (unheaped : ∀ address, value ≠ .heap address)
    (valueBoxed : ∀ {scalar : CertiLean.Runtime.Scalar} {type : Expr},
      value = .scalar scalar → context.localType localId = some type →
        Direct.isObjectType type = false) :
    ResetReuseEntryHeld context frame (localId :: held) masked indices size token flag
      (state.write localId value) :=
  ResetReuseEntryHeldCells.writeOwned (holds := holds) fresh maskedFresh tokenFresh
    flagFresh unheaped valueBoxed

section HeldBoxedScalar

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
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure} {next : Code .impure} {index : Nat}
    (valueShape : Clight1.BoxedScalarValue index declaration.value)
    (fit : index < 2 ^ 31)
    (objectType : Direct.isObjectType declaration.type = true)
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}

include environment boxHeader literalRefinement valueShape fit objectType

/--
**A boxed scalar `let` before the reuse switch of a reset block, with open enclosing cells.** A
`let y := v` of a value that lowers to `lean_box(index)` with `index < 2 ^ 31`
(`Clight1.BoxedScalarValue`: `◾` or a constructor without runtime fields) at an object type
extends a counted simulation of its continuation `next` from `headroom` at
`ResetReuseEntryHeldCells` of the owned locals `y :: held` to one of the `let` from `headroom` at
`ResetReuseEntryHeldCells` of `held`, with the same frame, masked locals, indices, size, token,
flag and open cells `cells`, at the same result relation, execution continuation, lexical root
`root` and Clight tail `clightTail`, for every program, runtime, primitives, context, frame, list
of locals, list of indices, list of cells and headroom, when `y` has a name that none of `held`,
`masked`, `token` and `flag` has. It is `countedBoxedScalarLetRecursive`: the `let` keeps the
state and binds the tagged value of `index` (`BoxedScalarValue.evalLet_result`), which is no heap
reference and no unboxed scalar (`ResetReuseEntryHeldCells.writeOwned`).
-/
theorem LocatedEntryRelation.countedHeldBoxedScalarCellsRecursive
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
      (.let declaration next) root clightTail :=
  LocatedEntryRelation.countedBoxedScalarLetRecursive (certified := certified) environment
    boxHeader literalRefinement valueShape fit objectType
    (fun holds evaluation => by
      obtain ⟨rfl, rfl⟩ := valueShape.evalLet_result evaluation
      exact holds.writeOwned fresh maskedFresh tokenFresh flagFresh (by nofun)
        fun same _ => by cases same)
    nextRecursive

/--
**A boxed scalar `let` before the reuse switch of a reset block.** A `let y := v` of a value that
lowers to `lean_box(index)` with `index < 2 ^ 31` (`Clight1.BoxedScalarValue`: `◾` or a
constructor without runtime fields) at an object type extends a counted simulation of its
continuation `next` from `headroom` at `ResetReuseEntryHeld` of the owned locals `y :: held` to
one of the `let` from `headroom` at `ResetReuseEntryHeld` of `held`, with the same frame, masked
locals, indices, size, token and flag, at the same result relation, execution continuation,
lexical root `root` and Clight tail `clightTail`, for every program, runtime, primitives, context,
frame, list of locals, list of indices and headroom, when `y` has a name that none of `held`,
`masked`, `token` and `flag` has. It is `countedBoxedScalarLetRecursive`: the `let` keeps the
state and binds the tagged value of `index` (`BoxedScalarValue.evalLet_result`), which is no heap
reference and no unboxed scalar (`ResetReuseEntryHeld.writeOwned`).
It is the case of no open enclosing cell of
`LocatedEntryRelation.countedHeldBoxedScalarCellsRecursive`.
-/
theorem LocatedEntryRelation.countedHeldBoxedScalarRecursive
    {size : Nat} {token flag : FVarId}
    (fresh : ∀ other ∈ held, other.name ≠ declaration.fvarId.name)
    (maskedFresh : ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
    (tokenFresh : token.name ≠ declaration.fvarId.name)
    (flagFresh : flag.name ≠ declaration.fvarId.name)
    {headroom : Nat}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (ResetReuseEntryHeld directContext frame (declaration.fvarId :: held) masked indices size
          token flag) next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom
      (ResetReuseEntryHeld directContext frame held masked indices size token flag)
      (.let declaration next) root clightTail := by
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  refine LocatedEntryRelation.countedHeldBoxedScalarCellsRecursive (certified := certified)
    (cells := []) environment boxHeader literalRefinement valueShape fit objectType fresh
    maskedFresh tokenFresh flagFresh ?_ valid avoids below unreserved located counts holds
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  exact nextRecursive valid avoids below unreserved located counts holds

end HeldBoxedScalar

section HeldCallLet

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
    {primitives base : Runtime.Primitives}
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CoveredCallRuns program runtime projectionIds base signatures)
    (images :
      ∀ ⦃name : Name⦄ ⦃values : List CertiLean.Runtime.Value⦄
        ⦃state finalState : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄,
        primitives.call name values state finalState result →
          CertiLean.Runtime.CallImages base.call 3 name values state finalState result)
    (around :
      CertiLean.Runtime.CallContractAround (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    {frame : List CertiLean.Runtime.Value} {size : Nat} {token flag : FVarId}
    {masked : List FVarId} {indices : List Nat}
    {held consumed kept : List FVarId} {declaration : LetDecl .impure} {next : Code .impure}
    {signature : CountedSignature certified program runtime} {ids : List FVarId}
    (callLet :
      CallLet program directContext lowered.function (CountedSignature.functions signatures)
        declaration)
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
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (tokenFresh : token.name ≠ declaration.fvarId.name)
    (flagFresh : flag.name ≠ declaration.fvarId.name)
    (maskedFresh : ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
    {headroom : Nat}
    (bounded : 1 + (headroom + signature.cost) < 2 ^ 31)

include runs images around callLet signature_eq arguments_eq parameterTypes resultTyped consumed_eq
    ownedIds reorder fresh resultBoxed notTail tokenFresh flagFresh maskedFresh bounded

/-- Transport an entry fact across a covered call using unchanged caller reads, then account for
    the assignment of the result. The callee need not preserve the caller's heap. -/
theorem LocatedEntryRelation.countedHeldCallLetFactsRecursive
    {before after : CertiLean.Runtime.State → Prop}
    (entry : ∀ {state}, before state →
      ResetReuseEntryHeld directContext frame held masked indices size token flag state)
    (advance : ∀ {state later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
      before state → (∀ id, later.read id = state.read id) →
      ResetReuseEntryHeld directContext frame (declaration.fvarId :: kept) masked indices size
        token flag (later.write declaration.fvarId value) →
      after (later.write declaration.fvarId value))
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        after next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation (headroom + signature.cost)
      before
      (.let declaration next) root clightTail := by
  have contract :
      CertiLean.Runtime.CallContract (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call :=
    fun callee flags cost arguments state state' result frame headroom flags_eq run =>
      runs.contract callee flags cost arguments state state' result frame headroom flags_eq
        (images run).toBase
  have function_eq : callLet.function = signature.callee.lowered.function := by
    have lookup := callLet.functionLookup
    simp only [CountedSignature.functions, signature_eq, Option.map_some] at lookup
    exact (Option.some.inj lookup).symm
  have flags_eq : signatureFlagsCosts signatures callLet.name =
      some (signature.callee.declaration.params.toList.map (·.borrow), signature.cost) := by
    simp [signatureFlagsCosts, signature_eq]
  have objects_eq := signatureObjects_of_eq signature_eq
  intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds
    sourceTyped
  exact countedCallLetRecursiveWith_of_lowering (extra := fun _ _ _ => True)
    (fact := fun state => before state ∧ SourceStateTyped directContext state)
    (nextExtra := fun _ _ _ => True) (above := fun _ _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ => trivial) callLet.toCallLetTarget notTail
    (callLet.argumentSetups arguments_eq)
    (by
      intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
      exact ⟨_, _, callLet.lowering_setup destination argumentsEmission argumentsLength
        argumentsLowering fresh⟩)
    (fun {sourceState evaluatedState values result} holds typed evaluation called => by
      have typedValues :=
        CallParameterTypes.parametersTyped typed parameterTypes evaluation
      have evaluation' :
          EvalArgs (Runtime.model primitives) sourceState
            (ids.map fun id => (.fvar id : Arg .impure)) values := by
        rw [← arguments_eq]
        exact evaluation
      have runBound : 1 + (headroom + signature.cost) < 2 ^ 31 := by omega
      have reachRun :
          (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
            CountedClightCallRun program runtime projectionIds
              signature.callee.lowered.function
              (GeneratedValueType · signature.callee.declaration.type)
              (headroom + signature.cost) headroom values sourceState
              evaluatedState result := by
        rcases entry holds.1 with ⟨cell, -, -, cellFact, tokenRead, -, -, -, -⟩ |
          ⟨-, covered, -⟩
        · obtain ⟨-, framed, away, allocated⟩ :=
            ResetCellFact.arguments cellFact tokenRead consumed_eq ownedIds reorder evaluation'
          obtain ⟨object, out⟩ := framed.cellOut
          obtain ⟨-, -, -, -, -, reads, -⟩ := (images called).2.2.1 cell object out away
          exact ⟨reads, runs.runImages signature_eq typedValues framed away allocated
            (images called) runBound⟩
        · replace covered := ResetCellsFact.nil_iff.mp covered
          obtain ⟨ownedValues, allocated⟩ :=
            coveredArguments consumed_eq (fun id member => .inl (ownedIds id member))
              covered evaluation'
          have entry :
              CertiLean.Source.Ownership.Invariant.Entry
                ((consumed ++ kept).filterMap sourceState.read ++ frame) sourceState
                sourceState :=
            covered.1.perm reorder
          rw [List.filterMap_append, List.append_assoc, ← ownedValues] at entry
          obtain ⟨reads, run⟩ :=
            runs.run signature_eq typedValues entry covered.2 allocated (images called).toBase
          exact ⟨reads, run _ runBound⟩
      have run :
          CountedClightCallRun program runtime projectionIds callLet.function
            (fun value => GeneratedValueType value declaration.type)
            (headroom + signature.cost) headroom values sourceState
            evaluatedState result := by
        rw [function_eq]
        exact reachRun.2.mono (resultTyped _) (by omega) (Nat.le_refl _)
      exact ⟨reachRun.1, run.above⟩)
    (fun {sourceState evaluatedState value} holds fits evaluation => by
      rw [callLet.value_eq] at evaluation
      obtain ⟨values, argumentsEvaluation, called⟩ := Source.evalLet_fap_inv evaluation
      have boxedArguments :
          CertiLean.Runtime.ObjectArgumentsBoxed
            (signatureObjects signatures callLet.name).1 values := by
        rw [objects_eq]
        refine CallParameterTypes.objectArgumentsBoxed
          (SourceStateTyped.objectLocalsBoxed holds.2 (owned := ids)) parameterTypes ?_
          argumentsEvaluation
        intro id member
        rw [arguments_eq] at member
        obtain ⟨other, otherMember, same⟩ := List.mem_map.mp member
        cases same
        exact otherMember
      rw [arguments_eq] at argumentsEvaluation
      obtain ⟨nextHeld, reads, -, -⟩ := (entry holds.1).callWithReads contract around flags_eq
        consumed_eq ownedIds reorder fits argumentsEvaluation boxedArguments (by omega) called
        (by
          rw [objects_eq]
          exact resultBoxed)
        fresh tokenFresh flagFresh maskedFresh
      exact advance holds.1 reads nextHeld)
    (nextRecursive.append_entryPremises [fun _ _ _ => True]) reservedValid rootAvoids
    rootBelow localsUnreserved located counts ⟨holds, sourceTyped⟩ trivial sourceTyped

/--
**A call `let` before the reuse switch of a reset block.** A call `let y := f ids` with the
premises of `ResetCallsReady.call` (`callLet` to `resultBoxed`) extends a counted simulation of its
continuation `next` from `headroom` at `ResetReuseEntryHeld` of the owned locals `y :: kept` to one
of the `let` from `headroom + c` at `ResetReuseEntryHeld` of the owned locals `held`, where `c` is
the cost of the signature of `f`, with the same frame, masked locals, indices, size, token and flag,
at the same result relation, execution continuation, lexical root `root` and Clight tail
`clightTail`, for every program, runtime, set of signatures and pair of primitives `primitives` and
`base`, under the premises `runs`, `images` and `around` of
`LocatedEntryRelation.countedResetCallsRecursive`, when the `let` is no tail call (`notTail`),
the name of `y` is not that of `token`, `flag` or a masked local, and `1 + (headroom + c) < 2 ^ 31`
(`bounded`). It is `countedCallLetRecursiveWith_of_lowering` at the fact `ResetReuseEntryHeld`
with a typed state. The callee's C run is `CoveredCallRuns.runImages` on the fast arm and
`runs.run` on the slow arm; the fact after the call is `ResetReuseEntryHeld.call`.
-/
theorem LocatedEntryRelation.countedHeldCallLetRecursive
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (ResetReuseEntryHeld directContext frame (declaration.fvarId :: kept) masked indices size
          token flag) next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation (headroom + signature.cost)
      (ResetReuseEntryHeld directContext frame held masked indices size token flag)
      (.let declaration next) root clightTail :=
  LocatedEntryRelation.countedHeldCallLetFactsRecursive runs images around callLet signature_eq
    arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder fresh resultBoxed notTail
    tokenFresh flagFresh maskedFresh bounded (fun holds => holds) (fun _ _ holds => holds)
    nextRecursive

end HeldCallLet

/-- `ResetBodyReady … caller signatures held lets held' cost`:
the call `let`s and boxed scalar `let`s of a reset block before its reuse switch, in any order,
from the owned locals `held` to the owned locals `held'`, at the summed callee cost `cost`. A call
`let` has the premises of `ResetCallsReady.call`. A boxed scalar `let y := v` lowers to
`lean_box(index)` with `index < 2 ^ 31` at an object type (`Clight1.BoxedScalarValue`: `◾` or a
constructor without runtime fields), costs nothing and puts `y` in front of the owned locals. -/
inductive ResetBodyReady {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface) (directContext : Direct.Context)
    (caller : Clight.Function)
    (signatures : Name → Option (CountedSignature certified program runtime)) :
    List FVarId → List (LetDecl .impure) → List FVarId → Nat → Prop where
  /-- No `let`. -/
  | nil {held : List FVarId} :
      ResetBodyReady certified program runtime directContext caller signatures held [] held 0
  /-- A call `let` on owned locals before the others. -/
  | call {held consumed kept held' : List FVarId} {declaration : LetDecl .impure}
      {lets : List (LetDecl .impure)} {signature : CountedSignature certified program runtime}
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
      (rest :
        ResetBodyReady certified program runtime directContext caller signatures
          (declaration.fvarId :: kept) lets held' cost) :
      ResetBodyReady certified program runtime directContext caller signatures held
        (declaration :: lets) held' (signature.cost + cost)
  /-- A boxed scalar `let` before the others. -/
  | boxedScalar {held held' : List FVarId} {declaration : LetDecl .impure}
      {lets : List (LetDecl .impure)} {index cost : Nat}
      (valueShape : Clight1.BoxedScalarValue index declaration.value)
      (fit : index < 2 ^ 31)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : ∀ other ∈ held, other.name ≠ declaration.fvarId.name)
      (rest :
        ResetBodyReady certified program runtime directContext caller signatures
          (declaration.fvarId :: held) lets held' cost) :
      ResetBodyReady certified program runtime directContext caller signatures held
        (declaration :: lets) held' cost


/-- Call `let`s are `let`s of `ResetBodyReady` with no boxed scalar `let`, for every list of
call `let`s. -/
theorem ResetCallsReady.toBody
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {directContext : Direct.Context}
    {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {held held' : List FVarId} {lets : List (LetDecl .impure)} {cost : Nat}
    (calls :
      ResetCallsReady certified program runtime directContext caller signatures held lets held'
        cost) :
    ResetBodyReady certified program runtime directContext caller signatures held lets held'
      cost := by
  induction calls with
  | nil => exact .nil
  | call callLet signature_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder
      fresh resultBoxed _ rest =>
      exact .call callLet signature_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds
        reorder fresh resultBoxed rest

/-- No call `let` of `ResetCallsReady` lowers to a boxed scalar: its value is a full
application, for every list of call `let`s, `let` among them and index. -/
theorem ResetCallsReady.notBoxed
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {directContext : Direct.Context}
    {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {held held' : List FVarId} {lets : List (LetDecl .impure)} {cost : Nat}
    (calls :
      ResetCallsReady certified program runtime directContext caller signatures held lets held'
        cost)
    {declaration : LetDecl .impure} (member : declaration ∈ lets) {index : Nat} :
    ¬ Clight1.BoxedScalarValue index declaration.value := by
  induction calls with
  | nil => nomatch member
  | call callLet _ _ _ _ _ _ _ _ _ _ rest =>
      rcases List.mem_cons.mp member with rfl | member
      · rw [callLet.value_eq]
        nofun
      · exact rest member

section ResetBodyCalls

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
    {primitives base : Runtime.Primitives}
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CoveredCallRuns program runtime projectionIds base signatures)
    (images :
      ∀ ⦃name : Name⦄ ⦃values : List CertiLean.Runtime.Value⦄
        ⦃state finalState : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄,
        primitives.call name values state finalState result →
          CertiLean.Runtime.CallImages base.call 3 name values state finalState result)
    (around :
      CertiLean.Runtime.CallContractAround (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    {frame : List CertiLean.Runtime.Value} {size : Nat} {token flag : FVarId}
    {masked : List FVarId} {indices : List Nat} {inner : Code .impure}
    (innerShape : ∀ resultId, inner ≠ .return resultId)
    {headroom cost : Nat} {held held' : List FVarId} {lets : List (LetDecl .impure)}

include runs images around innerShape

/--
**The call `let`s and boxed scalar `let`s before the reuse switch of a reset block.** The `let`s
`lets` of `ResetBodyReady … signatures held lets held' cost` extend a counted simulation of their
continuation `inner` from `headroom` at `ResetReuseEntryHeld` of the owned locals `held'` to one of
`lets` followed by `inner` from `headroom + cost` at `ResetReuseEntryHeld` of `held`, with the same
frame, masked locals, indices, size, token and flag, at the same result relation, execution
continuation, lexical root `root` and Clight tail `clightTail`, for every program, runtime, set of
signatures and pair of primitives `primitives` and `base`, under the premises of
`LocatedEntryRelation.countedResetCallsRecursive`, when every boxed scalar `let` of `lets` extends a
counted simulation of its continuation from the owned locals with its local in front to the owned
locals without it, at every headroom (`boxed`; it is
`LocatedEntryRelation.countedHeldBoxedScalarRecursive` under a program environment, a box header and
a literal refinement). By induction on `calls`: each call `let` is
`LocatedEntryRelation.countedHeldCallLetRecursive` and each boxed scalar `let` is `boxed`.
-/
theorem LocatedEntryRelation.countedResetBodyRecursive
    (calls :
      ResetBodyReady certified program runtime directContext lowered.function signatures held
        lets held' cost)
    (namesFresh :
      ∀ declaration ∈ lets, token.name ≠ declaration.fvarId.name ∧
        flag.name ≠ declaration.fvarId.name ∧
        ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
    (boxed :
      ∀ ⦃declaration : LetDecl .impure⦄, declaration ∈ lets →
        ∀ ⦃index : Nat⦄, Clight1.BoxedScalarValue index declaration.value → index < 2 ^ 31 →
        Direct.isObjectType declaration.type = true →
        ∀ ⦃kept : List FVarId⦄ ⦃next : Code .impure⦄ ⦃room : Nat⦄,
          (∀ other ∈ kept, other.name ≠ declaration.fvarId.name) →
          CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
              lowered functionContinuation executionContinuation targetLocals rootAllocation
              reserved rootMemory sourceJoins sourceResult resultRelation room
              (ResetReuseEntryHeld directContext frame (declaration.fvarId :: kept) masked indices
                size token flag) next root clightTail →
            CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
              lowered functionContinuation executionContinuation targetLocals rootAllocation
              reserved rootMemory sourceJoins sourceResult resultRelation room
              (ResetReuseEntryHeld directContext frame kept masked indices size token flag)
              (.let declaration next) root clightTail)
    (bounded : 1 + (headroom + cost) < 2 ^ 31)
    (innerRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (ResetReuseEntryHeld directContext frame held' masked indices size token flag) inner root
        clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation (headroom + cost)
      (ResetReuseEntryHeld directContext frame held masked indices size token flag)
      (lets.foldr (fun declaration code => .let declaration code) inner) root clightTail := by
  induction calls with
  | nil => exact innerRecursive
  | @call held consumed kept held' declaration lets signature ids cost callLet signature_eq
      arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder fresh resultBoxed _
      restRecursive =>
      obtain ⟨tokenFresh, flagFresh, maskedFresh⟩ := namesFresh declaration List.mem_cons_self
      have nextRecursive :=
        restRecursive (fun other member => namesFresh other (List.mem_cons_of_mem _ member))
          (fun _ member => boxed (List.mem_cons_of_mem _ member)) (by omega) innerRecursive
      have notTail : Direct.isTailCall directContext
          (.let declaration (lets.foldr (fun declaration code => .let declaration code) inner)) =
            false := by
        cases lets with
        | nil => cases inner <;> first | rfl | exact absurd rfl (innerShape _)
        | cons => rfl
      rw [show headroom + (signature.cost + cost) = headroom + cost + signature.cost by omega]
      exact LocatedEntryRelation.countedHeldCallLetRecursive runs images around callLet
        signature_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder fresh
        resultBoxed notTail tokenFresh flagFresh maskedFresh (by omega) nextRecursive
  | @boxedScalar held held' declaration lets index cost valueShape fit objectType fresh _
      restRecursive =>
      exact boxed List.mem_cons_self valueShape fit objectType fresh
        (restRecursive (fun other member => namesFresh other (List.mem_cons_of_mem _ member))
          (fun _ member => boxed (List.mem_cons_of_mem _ member)) bounded innerRecursive)

/--
**The call `let`s before the reuse switch of a reset block.** The call `let`s `lets` of
`ResetCallsReady … signatures held lets held' cost` extend a counted simulation of their
continuation `inner` from `headroom` at `ResetReuseEntryHeld` of the owned locals `held'` to one of
`lets` followed by `inner` from `headroom + cost` at `ResetReuseEntryHeld` of `held`, with the same
frame, masked locals, indices, size, token and flag, at the same result relation, execution
continuation, lexical root `root` and Clight tail `clightTail`, for every program, runtime, set of
signatures and pair of primitives `primitives` and `base`, when

* the calls by `base` of the names of `signatures` are covered (`runs`);
* every call of `primitives.call` is a call of `base` at three levels of its images
  (`CallImages base.call 3`, `images`);
* the calls of `primitives.call` keep the fast-arm fact beside the reuse cell (`around`);
* `inner` is no `return` (so no call `let` is a tail call, `innerShape`);
* no `let` binds the name of `token`, `flag` or a masked local (`namesFresh`);
* `1 + (headroom + cost) < 2 ^ 31` (`bounded`).

It is `LocatedEntryRelation.countedResetBodyRecursive` at `ResetCallsReady.toBody`, where no
`let` is a boxed scalar `let` (`ResetCallsReady.notBoxed`).
-/
theorem LocatedEntryRelation.countedResetCallsRecursive
    (calls :
      ResetCallsReady certified program runtime directContext lowered.function signatures held
        lets held' cost)
    (namesFresh :
      ∀ declaration ∈ lets, token.name ≠ declaration.fvarId.name ∧
        flag.name ≠ declaration.fvarId.name ∧
        ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
    (bounded : 1 + (headroom + cost) < 2 ^ 31)
    (innerRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (ResetReuseEntryHeld directContext frame held' masked indices size token flag) inner root
        clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation (headroom + cost)
      (ResetReuseEntryHeld directContext frame held masked indices size token flag)
      (lets.foldr (fun declaration code => .let declaration code) inner) root clightTail :=
  LocatedEntryRelation.countedResetBodyRecursive runs images around innerShape calls.toBody
    namesFresh (fun _ member _ shape => absurd shape (calls.notBoxed member)) bounded
    innerRecursive

end ResetBodyCalls

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The covered reset block with call `let`s and boxed scalar `let`s before its reuse switch.** Under
lexical entries anchored at `root` and before the Clight tail `clightTail`, every join declaration
`jp resetjp t f := (lets; callLets; jp reusejp z := body; cases f ...)` (`value`, `params`) whose
continuation `next` is a switch that `resetSwitchOf?` reads (`sw`, with the origin `x`, the
projections `released` and the incremented locals `masked`) has a counted simulation from the
headroom `headroom + cost + masked.length` at the fact `CoveredFact frame (x :: owned)`,
`ResetPositions x released masked indices` and `ObjectLocalsBoxed directContext (masked ++ owned)`,
for every program, runtime, set of signatures, pair of primitives `primitives` and `base`, frame,
list of owned locals and list of field indices, under the premises of
`countedCoveredResetReuseJoinRecursive` for the constructor and literal `let`s `lets` from `masked`,
`indices` and `owned` to `masked'`, `indices'` and `owned'` (`chain`, `literals`) and for the reuse
switch on the owned locals `held` after the calls (`slowReorder`, `fastReorder`, with `keptPairs`
over `masked'` and `indices'`), when the call `let`s and boxed scalar `let`s `callLets`, in any
order, go from the owned locals `masked' ++ owned'` to `held` at the summed callee cost `cost`
(`ResetBodyReady`, `calls`), `primitives` has the literal refinement at the 64-bit limits when one
of them is a boxed scalar `let` (`bodyLiterals`), the calls of `primitives.call` are covered as in
`LocatedEntryRelation.countedResetCallsRecursive` (`runs`, `images`, `around`), no `let` of
`callLets` binds the name of `t`, `f` or of a local of `masked'` (`namesFresh`), and
`1 + (headroom + cost) < 2 ^ 31` (`room`). It is `countedCoveredResetEntryRecursive` from the
headroom `headroom + cost`, whose body is the constructor `let`s
(`LocatedEntryRelation.countedResetLetsRecursive`), then the call and boxed scalar `let`s
(`LocatedEntryRelation.countedResetBodyRecursive`, whose boxed scalar `let`s are
`LocatedEntryRelation.countedHeldBoxedScalarRecursive`, at `ResetReuseEntryHeld` of
`masked' ++ owned'`, which is `ResetReuseEntry` of `owned'` and `masked'`), then the reuse block at
`held` (`LocatedEntryRelation.countedHeldReuseJoinCountedRecursive`).
-/
theorem JumpStructuralEnvironment.countedCoveredResetCallsJoinRecursive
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
    {primitives base : Runtime.Primitives}
    {ids : DataRuntimeHeaderClight.Identifiers}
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom cost : Nat}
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
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CoveredCallRuns program runtime ids.release.projection base signatures)
    (images :
      ∀ ⦃name : Name⦄ ⦃values : List CertiLean.Runtime.Value⦄
        ⦃state finalState : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄,
        primitives.call name values state finalState result →
          CertiLean.Runtime.CallImages base.call 3 name values state finalState result)
    (around :
      CertiLean.Runtime.CallContractAround (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {clightTail : List Clight.Statement}
    {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    {lets callLets : List (LetDecl .impure)} {masked' owned' held : List FVarId}
    {indices' : List Nat}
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
      ResetBodyReady certified program runtime directContext lowered.function signatures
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
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel token.fvarId alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag.fvarId = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (room : 1 + (headroom + cost) < 2 ^ 31)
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
    (reuseBodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context reuseJoin.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives ids.release.projection directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation ((sourceJoins.insert decl).insert reuseJoin)
              sourceResult resultRelation reuseJoin.value bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ => CoveredFact frame (z.fvarId :: restOwned) sourceState])) :
    CountedLocatedRecursiveWith program runtime primitives ids.release.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
      (headroom + cost + sw.masked.length)
      (fun source => CoveredFact frame (sw.origin :: owned) source ∧
        ResetPositions sw.origin sw.released sw.masked indices source ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) source)
      (.jp decl next) root clightTail := by
  have recursive :=
    JumpStructuralEnvironment.countedCoveredResetEntryRecursive (frame := frame)
      (targetLocals := targetLocals) (rootAllocation := rootAllocation) (reserved := reserved)
      (rootMemory := rootMemory) (sourceResult := sourceResult)
      (resultRelation := resultRelation) (clightTail := clightTail)
      projection_eq certificate
    composites_eq includes decrementRefinement checkedProgramInput directTarget exclusive
    objectLayout namesNodup incrementHeader decrementHeader functionNames compatibility
    argumentsEnvironment header structural switch params typed declarationType discriminantType
    releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct (by
      rw [value]
      intro bodyContinuation callContinuation_eq surfaceBody bodyInitialState bodyFinalState
        clightBodies bodyLowering
      refine LocatedEntryRelation.countedResetLetsRecursive constructorIncludes
        checkedProgramInput argumentsEnvironment.directContext_eq functionNames objectSetHeader
        room chain literals ?_
      rw [show ResetReuseEntry directContext frame owned' masked' indices' sw.size token.fvarId
          flag.fvarId = ResetReuseEntryHeld directContext frame (masked' ++ owned') masked'
            indices' sw.size token.fvarId flag.fvarId from
        funext fun _ => rfl]
      exact LocatedEntryRelation.countedResetBodyRecursive (held := masked' ++ owned')
        (masked := masked') (indices := indices') (size := sw.size) (token := token.fvarId)
        (flag := flag.fvarId) runs images around (fun _ shape => by cases shape) calls namesFresh
        (fun declaration member _ shape fit objectType _ _ _ fresh nextRecursive =>
          LocatedEntryRelation.countedHeldBoxedScalarRecursive argumentsEnvironment header
            (bodyLiterals member shape) shape fit objectType fresh
            (namesFresh declaration member).2.2 (namesFresh declaration member).1
            (namesFresh declaration member).2.1 nextRecursive)
        room
        (LocatedEntryRelation.countedHeldReuseJoinCountedRecursive constructorIncludes
          setterIncludes argumentsEnvironment objectSetHeader tagHeader setters littleEndian
          compatibility header
          structural reuseSwitch reuseTarget reuseParams flagType reference
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right headroom cost) 1) room)
          fits consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions
          fastReorder zFresh (fun same => by
            intro _ _ _ _ bodyLowering valid avoids below unreserved _ _ _ _ _ located counts
              holds
            exact reuseBodyRecursive (same.trans callContinuation_eq)
              bodyLowering valid avoids below unreserved located counts holds.1)))
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  exact recursive valid avoids below unreserved located counts
    ⟨holds.1, fun _ _ => holds.2.1, holds.2.2⟩

end CertiLean.CompCert.V318.Concrete.Runtime

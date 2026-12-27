/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Covered.Run
public import CertiLean.Simulation.Concrete.Heap.Reset.CallsRun

/-!
# Owned locals along the code, and the `dec` that may free

Whether a nonpersistent `dec x` may free the object of `x` and its release cascade depends on the
code that ran before it, not on the state alone: after `let y := x.i` the local `y` reads a field
whose count the field itself holds, and `y` is ready for a final `dec` only after an `inc y` gave
it a reference of its own. This module states the ownership of the locals as a fact indexed by
the code that runs next, and keeps it node by node.

* `ReadLet value`: the `let` values whose evaluation keeps the state, the erased value, the
  projections `oproj`, `uproj` and `sproj`, and `isShared` (`ReadLet.evalLet`).
* `OwnedFlow signature headroom owned code`: the owned locals `owned` along `code`. An `inc x n`
  adds `n` owned copies of `x` and uses `n` of the headroom, a nonpersistent `dec x 1 c false
  none` drops one owned copy of `x`, persistent `inc` and `dec` change nothing, a read `let` of a
  local that no owned local names keeps the owned locals, a call `let` of a callee whose borrow
  flags and cost `signature` gives, on owned locals, consumes the locals at the owned positions
  and owns its result, a constructor `let` with a runtime field moves its owned arguments into
  the new object and owns it, `cases` gives every alternative the same owned locals, `sset` and
  `uset` keep them, the `return` of an owned local and `unreach` end the code.
* `OwnedFlow.Holds signature context frame code state`: an `OwnedFlow` of `code` whose owned
  locals have the covered fact `CoveredFact frame owned state` and hold no unboxed scalar at a
  local of object type in `context` (`ObjectLocalsBoxed`), with room for its headroom in the
  counts (`CountsFit`) below the largest count.
* The step lemmas, for every frame, code and state: `Holds.increment`, `Holds.persistentIncrement`,
  `Holds.decrement`, `Holds.persistentDecrement`, `Holds.letStep` (read `let`s, calls whose call
  relation keeps `CertiLean.Runtime.CallContract` and whose result local is of object type
  only when the callee's result is, and constructors on locals of object type),
  `Holds.alternative` (and `Holds.arm` at the arm `selectAlt?` selects), `Holds.scalarSet` and
  `Holds.usizeSet`: each step of the source semantics at a node reaches `Holds` of the code that
  follows it. `Holds.scalarSetKeeps` and `Holds.usizeSetKeeps`: the stores keep `Holds` of every
  code; `Holds.strip` (with `OwnedFlow.chain`): the code after the front chain of stores on a
  local (`ScalarSetChain.strip`) has `Holds` at the same state.
* `Holds.decrementReady`: at a nonpersistent `dec x 1 c false none`, `x` is `DecrementReady`: at
  a final count its object is a constructor whose fields stay alive, or has count 1 and a release
  worklist that is `ReleaseReady` (`DecrementReady.of_cascadeHeap`).
* `Holds.objectArgumentsBoxed`: the arguments of a call `let` whose locals have the parameter
  types of a callee (`CallParameterTypes`) are no unboxed scalars at its parameters of object type;
  `Holds.returnBoxed`: a `return` of a local of object type returns no unboxed scalar.

The heap scope is that of `CoveredFact`: every object is uncounted or a single-threaded
constructor (`State.CascadeHeap`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.EmitC

/-- The `let` values whose evaluation keeps the state: the erased value, the object, machine-word
and scalar projections, and `isShared`. -/
def ReadLet : LetValue .impure → Prop
  | .erased => True
  | .oproj .. => True
  | .uproj .. => True
  | .sproj .. => True
  | .isShared .. => True
  | _ => False

/-- A read `let` keeps the state of the counted model, for every primitives, type and result. -/
theorem ReadLet.evalLet {primitives : CertiLean.Runtime.Primitives}
    {state later : (CertiLean.Runtime.model primitives).State} {type : Expr}
    {value : LetValue .impure} {result : (CertiLean.Runtime.model primitives).Value}
    (reads : ReadLet value)
    (evaluation :
      EvalLet (CertiLean.Runtime.model primitives) state type value later result) :
    later = state := by
  cases evaluation with
  | erased => rfl
  | objectProjection _ projection =>
      exact CertiLean.Runtime.ObjectProjection.preservesState projection
  | usizeProjection _ projection =>
      exact CertiLean.Runtime.USizeProjection.preservesState projection
  | scalarProjection _ projection =>
      exact CertiLean.Runtime.ScalarProjection.preservesState projection
  | isShared _ shared => exact CertiLean.Runtime.IsShared.preservesState shared
  | _ => exact (reads : False).elim

/--
`OwnedFlow signature headroom owned code`: the owned locals `owned` along `code`, with
`headroom` the total of the increments that `code` makes. `signature` gives the borrow flags and
the increment cost of each callee.
-/
inductive OwnedFlow (signature : Name → Option (List Bool × Nat)) :
    Nat → List FVarId → Code .impure → Prop where
  /-- `return x` of an owned local `x` ends the code: the result passes one owned reference to
  the caller. -/
  | «return» {headroom : Nat} {owned : List FVarId} (fvarId : FVarId) (owned_mem : fvarId ∈ owned) :
      OwnedFlow signature headroom owned (.return fvarId)
  /-- `unreach` ends the code. -/
  | unreach {headroom : Nat} {owned : List FVarId} (type : Expr) :
      OwnedFlow signature headroom owned (.unreach type)
  /-- `inc x n c false; next`: `x` gains `n` owned copies. -/
  | inc {headroom : Nat} {owned : List FVarId} {objectId : FVarId} {count : Nat}
      {check : Bool} {next : Code .impure}
      (nextFlow : OwnedFlow signature headroom (List.replicate count objectId ++ owned) next) :
      OwnedFlow signature (headroom + count) owned (.inc objectId count check false next)
  /-- `dec x 1 c false none; next` of an owned local `x` (at any position, `reorder`): one owned
  copy of `x` is dropped. -/
  | dec {headroom : Nat} {owned kept : List FVarId} {objectId : FVarId} {check : Bool}
      {next : Code .impure} (reorder : owned.Perm (objectId :: kept))
      (nextFlow : OwnedFlow signature headroom kept next) :
      OwnedFlow signature headroom owned (.dec objectId 1 check false none next)
  /-- A persistent `inc` keeps the owned locals. -/
  | persistentInc {headroom : Nat} {owned : List FVarId} {objectId : FVarId} {count : Nat}
      {check : Bool} {next : Code .impure} (nextFlow : OwnedFlow signature headroom owned next) :
      OwnedFlow signature headroom owned (.inc objectId count check true next)
  /-- A persistent `dec` keeps the owned locals. -/
  | persistentDec {headroom : Nat} {owned : List FVarId} {objectId : FVarId} {count : Nat}
      {check : Bool} {objects : Option Nat} {next : Code .impure}
      (nextFlow : OwnedFlow signature headroom owned next) :
      OwnedFlow signature headroom owned (.dec objectId count check true objects next)
  /-- A read `let y := v; next` (`ReadLet v`), where no owned local has the name of `y`, keeps
  the owned locals. -/
  | read {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} (reads : ReadLet declaration.value)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextFlow : OwnedFlow signature headroom owned next) :
      OwnedFlow signature headroom owned (.let declaration next)
  /-- A call `let y := f ids; next` on owned locals `ids` of a callee with borrow flags `flags`
  and cost `cost`: the locals at the owned positions, `consumed`, pass their references to the
  callee, and the owned locals of `next` are `y` and the others, `kept`. -/
  | call {headroom cost : Nat} {owned consumed kept ids : List FVarId} {flags : List Bool}
      {declaration : LetDecl .impure} {next : Code .impure} {callee : Name}
      {arguments : Array (Arg .impure)}
      (value_eq : declaration.value = .fap callee arguments)
      (arguments_eq : arguments.toList = ids.map fun id => (.fvar id : Arg .impure))
      (signature_eq : signature callee = some (flags, cost))
      (consumed_eq : CertiLean.Runtime.ownedArguments flags ids = consumed)
      (ownedIds : ∀ id ∈ ids, id ∈ owned)
      (reorder : owned.Perm (consumed ++ kept))
      (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
      (nextFlow : OwnedFlow signature headroom (declaration.fvarId :: kept) next) :
      OwnedFlow signature (headroom + cost) owned (.let declaration next)
  /-- `cases`: every alternative has the same owned locals. -/
  | cases {headroom : Nat} {owned : List FVarId} {switch : Cases .impure}
      (arms : ∀ alternative ∈ switch.alts.toList,
        OwnedFlow signature headroom owned alternative.getCode) :
      OwnedFlow signature headroom owned (.cases switch)
  /-- A scalar store keeps the owned locals. -/
  | sset {headroom : Nat} {owned : List FVarId} {objectId valueId : FVarId}
      {index offset : Nat} {type : Expr} {next : Code .impure}
      (nextFlow : OwnedFlow signature headroom owned next) :
      OwnedFlow signature headroom owned (.sset objectId index offset valueId type next)
  /-- A machine-word store keeps the owned locals. -/
  | uset {headroom : Nat} {owned : List FVarId} {objectId valueId : FVarId} {index : Nat}
      {next : Code .impure} (nextFlow : OwnedFlow signature headroom owned next) :
      OwnedFlow signature headroom owned (.uset objectId index valueId next)
  /-- A constructor `let y := ctor info xs; next` with a runtime field, on owned locals `xs`
  (`consumed`): their references move into the new object, and the owned locals of `next` are
  `y` and the others, `kept`. -/
  | ctor {headroom : Nat} {owned consumed kept : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {info : CtorInfo} {arguments : Array (Arg .impure)}
      (value_eq : declaration.value = .ctor info arguments)
      (arguments_eq : arguments.toList = consumed.map fun id => (.fvar id : Arg .impure))
      (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
      (reorder : owned.Perm (consumed ++ kept))
      (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
      (nextFlow : OwnedFlow signature headroom (declaration.fvarId :: kept) next) :
      OwnedFlow signature headroom owned (.let declaration next)

/-- The code after a chain of stores on one local has the owned locals and headroom of the
chain, for every chain. -/
theorem OwnedFlow.chain {signature : Name → Option (List Bool × Nat)} {headroom : Nat}
    {owned : List FVarId} {target : FVarId} {tail code : Code .impure}
    (chain : ScalarSetChain target tail code) (flow : OwnedFlow signature headroom owned code) :
    OwnedFlow signature headroom owned tail := by
  induction chain with
  | nil => exact flow
  | scalarSet _ _ _ continued => cases flow with | sset nextFlow => exact continued nextFlow
  | usizeSet _ _ continued => cases flow with | uset nextFlow => exact continued nextFlow

/-- `OwnedFlow.Holds signature context frame code state`: some `OwnedFlow` of `code` has owned
locals at the covered fact with the frame `frame` at `state`, none of which holds an unboxed
scalar at a local of object type in `context` (`ObjectLocalsBoxed`), and a headroom for which the
counts of `state` have room (`CountsFit`) below the largest count. -/
def OwnedFlow.Holds (signature : Name → Option (List Bool × Nat)) (context : Direct.Context)
    (frame : List CertiLean.Runtime.Value) (code : Code .impure)
    (state : CertiLean.Runtime.State) : Prop :=
  ∃ headroom owned, OwnedFlow signature headroom owned code ∧ CoveredFact frame owned state ∧
    ObjectLocalsBoxed context owned state ∧ CountsFit headroom state ∧ 1 + headroom < 2 ^ 31

namespace OwnedFlow.Holds

variable {signature : Name → Option (List Bool × Nat)} {context : Direct.Context}
  {frame : List CertiLean.Runtime.Value} {state later : CertiLean.Runtime.State}

/-- **The `inc` step.** A nonpersistent `inc x n c` reaches `Holds` of the code after it: `x`
gains `n` owned copies (`OwnedLocalsCovered.increment`), within the room of the headroom. -/
theorem increment {objectId : FVarId} {count : Nat} {check : Bool} {next : Code .impure}
    {value : CertiLean.Runtime.Value}
    (holds : Holds signature context frame (.inc objectId count check false next) state)
    (read : state.read objectId = some value)
    (step : CertiLean.Runtime.Increment value count check false state later) :
    Holds signature context frame next later := by
  obtain ⟨headroom, owned, flow, fact, ownedBoxed, fits, bounded⟩ := holds
  cases flow with
  | @inc rest _ _ _ _ _ nextFlow =>
    have room : CountsFit count state := fits.mono (Nat.le_add_left count rest)
    exact ⟨rest, _, nextFlow,
      ⟨fact.1.increment read step, fact.2.1.increment step,
        fact.2.2.increment step fun address object references _ lookup single => by
          have own := room address object lookup
          rw [single] at own
          exact own⟩,
      ownedBoxed.increment read step, fits.increment step, by omega⟩

/-- A persistent `inc` keeps the owned locals: `Holds` of the code after it at the same state (a
persistent `Increment` keeps the state). -/
theorem persistentIncrement {objectId : FVarId} {count : Nat} {check : Bool}
    {next : Code .impure}
    (holds : Holds signature context frame (.inc objectId count check true next) state) :
    Holds signature context frame next state := by
  obtain ⟨headroom, owned, flow, fact, ownedBoxed, fits, bounded⟩ := holds
  cases flow with
  | persistentInc nextFlow => exact ⟨headroom, owned, nextFlow, fact, ownedBoxed, fits, bounded⟩

/-- **The `dec` that may free.** At a nonpersistent `dec x 1 c false none`, `x` is
`DecrementReady`: `x` is owned, so its object at a final count is a constructor whose fields
stay alive, or has count 1 and a `ReleaseReady` worklist (`DecrementReady.of_cascadeHeap`). -/
theorem decrementReady {objectId : FVarId} {check : Bool} {next : Code .impure}
    (holds : Holds signature context frame (.dec objectId 1 check false none next) state) :
    DecrementReady objectId state := by
  obtain ⟨_, _, flow, fact, _, _, _⟩ := holds
  cases flow with
  | dec reorder _ =>
    exact DecrementReady.of_cascadeHeap fact.1 (reorder.mem_iff.mpr (List.mem_cons_self ..))
      fact.2.1 fact.2.2

/-- **The `dec` step.** A nonpersistent `dec x 1 c false none` of the value of `x`, at every
count, reaches `Holds` of the code after it: one owned copy of `x` is dropped
(`CoveredFact.decrement`), and the release keeps the room (`CountsFit.decrement`). -/
theorem decrement {objectId : FVarId} {check : Bool} {next : Code .impure}
    {value : CertiLean.Runtime.Value}
    (holds : Holds signature context frame (.dec objectId 1 check false none next) state)
    (read : state.read objectId = some value)
    (step : CertiLean.Runtime.ReferenceDecrement value 1 check false none state later) :
    Holds signature context frame next later := by
  obtain ⟨headroom, owned, flow, fact, ownedBoxed, fits, bounded⟩ := holds
  cases flow with
  | dec reorder nextFlow =>
    exact ⟨headroom, _, nextFlow, fact.decrement reorder read step,
      (ownedBoxed.of_read step.preserves_read).subset fun _ member =>
        reorder.symm.subset (List.mem_cons_of_mem _ member),
      fits.decrement step, bounded⟩

/-- A persistent `dec` keeps the owned locals: `Holds` of the code after it at the same state (a
persistent `ReferenceDecrement` keeps the state). -/
theorem persistentDecrement {objectId : FVarId} {count : Nat} {check : Bool}
    {objects : Option Nat} {next : Code .impure}
    (holds : Holds signature context frame (.dec objectId count check true objects next) state) :
    Holds signature context frame next state := by
  obtain ⟨headroom, owned, flow, fact, ownedBoxed, fits, bounded⟩ := holds
  cases flow with
  | persistentDec nextFlow => exact ⟨headroom, owned, nextFlow, fact, ownedBoxed, fits, bounded⟩

/-- **The `let` step.** A `let y := v` that evaluates to `result` at `later` reaches `Holds` of
the code after it at `later` with `y` bound to `result`: a read `let` keeps the state and writes
a local that no owned local names (`OwnedLocalsCovered.write`), and a call `let` passes the owned
arguments to the callee and owns its result (`OwnedLocalsCovered.call_frameWith`), when the call
relation of `primitives` keeps the ownership contract `CallContract signature objects`, the
arguments at object positions are boxed (`boxed`) and the result local of a call of a name of
`signature` has no object type unless `objects` gives the callee an object result
(`resultScalar`), and a constructor `let` with a
runtime field moves its arguments, locals of object type in `context` (`objectTypes`), into the
new object and owns it (`CoveredFact.constructorLet`). -/
theorem letStep {objects : Name → List Bool × Bool} {primitives : CertiLean.Runtime.Primitives}
    {context : Direct.Context} {declaration : LetDecl .impure} {next : Code .impure}
    {result : CertiLean.Runtime.Value}
    (contract : CertiLean.Runtime.CallContract signature objects primitives.call)
    (boxed : ∀ callee arguments values, declaration.value = .fap callee arguments →
      EvalArgs (CertiLean.Runtime.model primitives) state arguments.toList values →
        CertiLean.Runtime.ObjectArgumentsBoxed (objects callee).1 values)
    (resultScalar : ∀ callee arguments, declaration.value = .fap callee arguments →
      (signature callee).isSome = true → (objects callee).2 = false →
        ScalarLocal context declaration.fvarId)
    (objectTypes : ∀ info arguments, declaration.value = .ctor info arguments →
      ∀ id, (.fvar id : Arg .impure) ∈ arguments.toList →
        ∃ type, context.localType id = some type ∧ Direct.isObjectType type = true)
    (holds : Holds signature context frame (.let declaration next) state)
    (evaluation :
      EvalLet (CertiLean.Runtime.model primitives) state declaration.type declaration.value
        later result) :
    Holds signature context frame next (later.write declaration.fvarId result) := by
  obtain ⟨headroom, owned, flow, fact, ownedBoxed, fits, bounded⟩ := holds
  cases flow with
  | read reads fresh nextFlow =>
    obtain rfl := reads.evalLet evaluation
    exact ⟨headroom, owned, nextFlow, ⟨fact.1.write fresh, fact.2.1.write _ _, fact.2.2.write _ _⟩,
      ownedBoxed.write_fresh fresh, fits.write _ _, bounded⟩
  | @call rest cost _ consumed kept ids flags _ _ callee arguments value_eq arguments_eq
      signature_eq consumed_eq ownedIds reorder fresh nextFlow =>
    rw [value_eq] at evaluation
    obtain ⟨values, argumentsEvaluation, called⟩ := Source.evalLet_fap_inv evaluation
    have boxedArguments := boxed callee arguments values value_eq argumentsEvaluation
    rw [arguments_eq] at argumentsEvaluation
    obtain ⟨ownedValues, allocated⟩ :=
      coveredArguments_of_owned consumed_eq (fun id member => .inl (ownedIds id member)) fact.1
        argumentsEvaluation
    obtain ⟨covered, children, cascade, fits', reads, boxedResult⟩ :=
      (fact.1.perm reorder).call_frameWith contract (fun _ _ _ heap => heap.write _ _)
        signature_eq fact.2 fits ownedValues allocated boxedArguments bounded called fresh
    refine ⟨rest, _, nextFlow, ⟨covered, children, cascade⟩, ?_, fits', by omega⟩
    exact ((ownedBoxed.of_read reads).subset fun _ member =>
        reorder.symm.subset (List.mem_append_right _ member)).write
      (by
        intro scalar type isScalar lookup
        cases objectResult : (objects callee).2
        · exact resultScalar callee arguments value_eq (by rw [signature_eq]; rfl) objectResult
            type lookup
        · exact absurd isScalar (boxedResult objectResult scalar))
  | @ctor _ _ consumed kept _ _ info arguments value_eq arguments_eq reference reorder fresh
      nextFlow =>
    have fact' :=
      fact.constructorLet (directContext := context) value_eq arguments_eq reference
        (fun id member => objectTypes info arguments value_eq id
          (arguments_eq ▸ List.mem_map_of_mem member))
        reorder fresh ownedBoxed evaluation
    rw [value_eq] at evaluation
    obtain ⟨values, -, rfl, rfl⟩ := EvalLet.referenceConstructor_eq reference evaluation
    exact ⟨headroom, _, nextFlow, fact',
      ((ownedBoxed.of_read (CertiLean.Runtime.State.read_allocateConstructor state info
          values)).subset fun _ member =>
        reorder.symm.subset (List.mem_append_right _ member)).write
        (fun isScalar _ => by cases isScalar),
      (fits.allocateConstructor bounded info values).write _ _, bounded⟩

/-- **The `cases` step.** Every alternative of a `cases` has `Holds` at the same state. -/
theorem alternative {switch : Cases .impure} {alternative : Alt .impure}
    (holds : Holds signature context frame (.cases switch) state)
    (member : alternative ∈ switch.alts.toList) :
    Holds signature context frame alternative.getCode state := by
  obtain ⟨headroom, owned, flow, fact, ownedBoxed, fits, bounded⟩ := holds
  cases flow with
  | cases arms => exact ⟨headroom, owned, arms alternative member, fact, ownedBoxed, fits, bounded⟩

/-- The arm that `selectAlt?` selects at a tag has `Holds` at the same state. -/
theorem arm {switch : Cases .impure} {tag : Nat} {body : Code .impure}
    (holds : Holds signature context frame (.cases switch) state)
    (selection : selectAlt? tag switch.alts.toList = some body) :
    Holds signature context frame body state := by
  obtain ⟨alternative, member, rfl⟩ := selectAlt?_mem selection
  exact holds.alternative member

/-- The code after the front chain of stores on `target` (`ScalarSetChain.strip`) has `Holds` at
the same state, for every code. -/
theorem strip (target : FVarId) {code : Code .impure}
    (holds : Holds signature context frame code state) :
    Holds signature context frame (ScalarSetChain.strip target code) state := by
  obtain ⟨headroom, owned, flow, fact, ownedBoxed, fits, bounded⟩ := holds
  exact ⟨headroom, owned, OwnedFlow.chain (ScalarSetChain.strip_chain target code) flow, fact,
    ownedBoxed, fits, bounded⟩

/-- A scalar store keeps `Holds` of every code (`CoveredFact.scalarSet`, `CountsFit.scalarSet`). -/
theorem scalarSetKeeps {byteOrder : CertiLean.Runtime.ByteOrder} {code : Code .impure}
    {wordIndex byteOffset : Nat} {valueType : Expr} {object value : CertiLean.Runtime.Value}
    (holds : Holds signature context frame code state)
    (step :
      CertiLean.Runtime.ScalarSet byteOrder object wordIndex byteOffset value valueType state
        later) :
    Holds signature context frame code later := by
  obtain ⟨headroom, owned, flow, fact, ownedBoxed, fits, bounded⟩ := holds
  exact ⟨headroom, owned, flow, fact.scalarSet step, ownedBoxed.of_read step.preserves_read,
    fits.scalarSet step, bounded⟩

/-- A machine-word store keeps `Holds` of every code (`CoveredFact.usizeSet`,
`CountsFit.usizeSet`). -/
theorem usizeSetKeeps {code : Code .impure} {wordIndex : Nat}
    {object value : CertiLean.Runtime.Value} (holds : Holds signature context frame code state)
    (step : CertiLean.Runtime.USizeSet object wordIndex value state later) :
    Holds signature context frame code later := by
  obtain ⟨headroom, owned, flow, fact, ownedBoxed, fits, bounded⟩ := holds
  exact ⟨headroom, owned, flow, fact.usizeSet step, ownedBoxed.of_read step.preserves_read,
    fits.usizeSet step, bounded⟩

/-- A scalar store reaches `Holds` of the code after it (`scalarSetKeeps`). -/
theorem scalarSet {byteOrder : CertiLean.Runtime.ByteOrder} {objectId valueId : FVarId}
    {index offset wordIndex byteOffset : Nat} {type valueType : Expr} {next : Code .impure}
    {object value : CertiLean.Runtime.Value}
    (holds : Holds signature context frame (.sset objectId index offset valueId type next) state)
    (step :
      CertiLean.Runtime.ScalarSet byteOrder object wordIndex byteOffset value valueType state
        later) :
    Holds signature context frame next later := by
  obtain ⟨headroom, owned, flow, fact, ownedBoxed, fits, bounded⟩ := holds
  cases flow with
  | sset nextFlow =>
    exact scalarSetKeeps ⟨headroom, owned, nextFlow, fact, ownedBoxed, fits, bounded⟩ step

/-- A machine-word store reaches `Holds` of the code after it (`usizeSetKeeps`). -/
theorem usizeSet {objectId valueId : FVarId} {index wordIndex : Nat} {next : Code .impure}
    {object value : CertiLean.Runtime.Value}
    (holds : Holds signature context frame (.uset objectId index valueId next) state)
    (step : CertiLean.Runtime.USizeSet object wordIndex value state later) :
    Holds signature context frame next later := by
  obtain ⟨headroom, owned, flow, fact, ownedBoxed, fits, bounded⟩ := holds
  cases flow with
  | uset nextFlow =>
    exact usizeSetKeeps ⟨headroom, owned, nextFlow, fact, ownedBoxed, fits, bounded⟩ step

/-- **The boxed arguments of a call.** At a call `let` with `Holds`, the arguments, whose locals
have in `context` the types of the parameters `parameters` (`CallParameterTypes`), are no unboxed
scalars at the parameters of object type: they are owned locals of `ObjectLocalsBoxed`
(`CallParameterTypes.objectArgumentsBoxed`). For every callee, parameters and values. -/
theorem objectArgumentsBoxed {primitives : CertiLean.Runtime.Primitives}
    {declaration : LetDecl .impure} {next : Code .impure} {callee : Name}
    {arguments : Array (Arg .impure)} {parameters : List (Param .impure)}
    {values : List CertiLean.Runtime.Value}
    (holds : Holds signature context frame (.let declaration next) state)
    (value_eq : declaration.value = .fap callee arguments)
    (types : CallParameterTypes context arguments.toList parameters)
    (evaluation :
      EvalArgs (CertiLean.Runtime.model primitives) state arguments.toList values) :
    CertiLean.Runtime.ObjectArgumentsBoxed
      (parameters.map fun parameter => Direct.isObjectType parameter.type) values := by
  obtain ⟨headroom, owned, flow, fact, ownedBoxed, fits, bounded⟩ := holds
  cases flow with
  | call called arguments_eq _ _ ownedIds _ _ _ =>
    rw [value_eq] at called
    injection called with same_callee same_arguments
    subst same_callee same_arguments
    refine types.objectArgumentsBoxed ownedBoxed (fun id member => ?_) evaluation
    rw [arguments_eq] at member
    obtain ⟨other, other_mem, same⟩ := List.mem_map.mp member
    cases same
    exact ownedIds _ other_mem
  | read reads => rw [value_eq] at reads; exact reads.elim
  | ctor built => rw [value_eq] at built; cases built

/-- **The boxed result.** A `return x` with `Holds`, of a local `x` of object type in `context`,
returns no unboxed scalar: `x` is owned (`OwnedFlow.return`), so `ObjectLocalsBoxed` holds at it.
For every value and type. -/
theorem returnBoxed {fvarId : FVarId} {value : CertiLean.Runtime.Value} {type : Expr}
    (holds : Holds signature context frame (.return fvarId) state)
    (read : state.read fvarId = some value) (lookup : context.localType fvarId = some type)
    (objectType : Direct.isObjectType type = true) :
    ∀ scalar, value ≠ .scalar scalar := by
  obtain ⟨_, _, flow, _, ownedBoxed, _, _⟩ := holds
  cases flow with
  | «return» _ owned_mem =>
    rintro scalar rfl
    have scalarType := ownedBoxed owned_mem read lookup
    rw [objectType] at scalarType
    cases scalarType

end OwnedFlow.Holds

end CertiLean.CompCert.V318.Concrete.Runtime

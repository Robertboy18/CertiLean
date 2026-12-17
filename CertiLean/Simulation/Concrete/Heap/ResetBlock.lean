/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Contract.OwnedBigRun
import CertiLean.Simulation.Concrete.Heap.CountedJoin
import CertiLean.Simulation.Concrete.Heap.CoveredRun
import CertiLean.Simulation.Concrete.Heap.DeleteReset
import CertiLean.Simulation.Concrete.Heap.ResetCells

/-!
# The jump into the body of a `resetjp`

Lean's reset expansion puts `del t` at the head of the body of the join point `resetjp t f`, which
both arms of the `isShared` switch enter by a jump (`resetSwitchOf?`).

* `JumpStructuralEnvironment.countedDeleteJumpRecursive`: a jump to join points whose body is
  `del token; rest` has a counted simulation when `rest` has one from every continuation with the
  call continuation of the jump, at the Clight tail `[]` and from unanchored located entries. The
  body emits no join point when `rest` emits none, so its lowered join points are `[]`
  (`EmittedCodeLowering.clightJoins_eq_nil`); the deletion is the counted `del` step
  (`LocatedEntryRelation.countedDeleteRecursive`) from the fact that binding the jump arguments
  gives, and the simulation is anchored at the root of the jump
  (`CountedLocatedRecursiveWith.anchor`).
* `ResetCellFact frame owned cell pending`: the state along the fast arm of the switch, where the
  token names the reuse cell `cell` (count 1, its edges not counted) and `pending` holds the values
  of the fields not yet released. `ResetCellFact.ofCoveredFact`: the covered fact at an exclusive
  token gives it (`State.CoversExcept.toReuseCell`). `ResetCellFact.write`: a fresh local keeps the
  fact.
  `ResetCellFact.decrementReady`: the first pending field, read by a local, is ready for its final
  `dec` outside the cell (`DecrementReady.of_coversExcept`). `ResetCellFact.referenceDecrement`:
  its release keeps the fact for the other pending fields; a release from a cover outside the cells
  frees no object of a root (`SynchronousRelease.heap_isSome_of_coversExcept`) and no child of an
  object outside the cells (`SynchronousRelease.childrenPresent_outside`).
  `ResetCellFact.deleteObject`: with no pending field, `del token` of the token in front of the
  owned locals reaches the covered fact (`CoveredFact`) of the other owned locals; erasing the cell
  removes exactly the edges that the fact does not count
  (`State.eraseObject_heapOwnedCount_except`). Each holds for every frame, list of owned locals,
  cell and state. `ResetCellFact` is the abbreviation of `ResetCellsFact` at `[cell]`, and
  `ofCoveredFact`, `write`, `perm`, `decrementReady`, `referenceDecrement` and
  `heap_cell_of_referenceDecrement` are the cases `[cell]` of the lemmas of `ResetCellsFact`.
* `ResetArmFact frame owned x cell fields j c code`: the state at the code `code` of a fast arm on
  `x`, whose pending fields are the fields of the cell at the indices that the arm still projects
  (`Source.Ownership.releasedFields_pair`) and whose projected locals have object types
  (`Source.Ownership.releasedTyped`, `ResetArmFact.objectType`).
  `LocatedEntryRelation.countedReleasedFieldsAtCells`:
  every fast arm has a counted simulation from `ResetArmCellsFact` when its jump has one, whatever
  the counts of the fields, for every frame, list of owned locals, list of open enclosing cells,
  cell and list of fields; `ResetArmFact` is its case at no open cell.
  `ResetArmFact.ofCoveredFact`: the covered fact at `x` gives it at the entry of the arm.
  `ResetArmCellsFact` is the same fact with the reuse cells of enclosing reset blocks open
  (`ResetArmFact` is its abbreviation at no open cell); its `projection`, `decrementReady`,
  `referenceDecrement`, `objectType`, `ofCellsFact`, `of_exclusiveLive` and `bindJump` give the
  lemmas of `ResetArmFact` with no enclosing open cell.
* `JumpStructuralEnvironment.countedResetArmJumpRecursive`: the jump `jmp j x c` that ends a fast
  arm, into join points `j (token flag)` whose body is `del token; rest`, has a counted simulation
  at `ResetArmFact` when `rest` has one at the covered fact of the other owned locals: binding `x`
  to `token` gives the fast-arm fact with no pending field (`ResetArmFact.bindJump`, the parse
  `Source.Ownership.releasedFields_jmp`, `ResetCellFact.perm`), `token` names a counted constructor
  (`ResetCellFact.deleteLive`), and `del token` reaches the covered fact
  (`ResetCellFact.deleteObject`).
* `JumpStructuralEnvironment.countedResetFastArmRecursive`: the whole fast arm from the fact
  `keptFact ∧ ExclusiveLive x` that the switch hands to it, when that fact gives `ResetArmFact` at
  some cell (`ResetArmFact.of_exclusiveLive`); the cell is only an entry premise
  (`CountedLocatedRecursiveWith.of_exists`).
* `JumpStructuralEnvironment.countedResetSlowJumpRecursive`: the jump `jmp j ◾ c` that ends a slow
  arm, into the same join points, has a counted simulation at the covered fact `CoveredFact frame
  owned` when `rest` has one at that fact: binding the arguments keeps it and `token` reads the
  erased value (`CoveredFact.bindErasedJump`), whose deletion keeps the state.
* `JumpStructuralEnvironment.countedResetSlowArmRecursive`: the whole slow arm
  `(inc z)*; dec x; jmp j ◾ c` that `maskedFields` parses, from `CoveredFact frame (x :: owned)`
  at the headroom plus the number of incremented locals, when `rest` has a counted simulation at
  `CoveredFact frame (masked ++ owned)`.
* `LocatedEntryRelation.countedResetSlowArmCellsWith`: the slow arm up to its jump inside open
  reuse cells that the frame names, from `ResetCellsFact frame (x :: owned) cells []`, when no
  incremented local names an open cell; `LocatedEntryRelation.countedResetSlowArmWith` is its case
  at no open cell.
-/
namespace CertiLean.Source.Ownership

open Lean Lean.Compiler.LCNF

/-- The parse of a fast arm that starts with `let u := oproj[i] x; dec u`: `releasedFields` returns
the pair `(u, i)` in front of the parse of the code after it, at some fuel, for every arm. -/
theorem releasedFields_pair {j x c : FVarId} {fuel : Nat} {declaration : LetDecl .impure}
    {index : Nat} {next : Code .impure} {released : List (FVarId × Nat)}
    (value : declaration.value = .oproj index x)
    (parsed : releasedFields j x c fuel
      (.let declaration (.dec declaration.fvarId 1 true false none next)) = some released) :
    ∃ fuel' rest, releasedFields j x c fuel' next = some rest ∧
      released = (declaration.fvarId, index) :: rest := by
  cases fuel with
  | zero => simp [releasedFields] at parsed
  | succ fuel =>
      obtain ⟨u, binderName, type, declared⟩ := declaration
      simp only at value
      subst value
      simp only [releasedFields, beq_self_eq_true, Bool.and_self, ↓reduceIte,
        Option.map_eq_some_iff] at parsed
      obtain ⟨rest, parsedNext, same⟩ := parsed
      exact ⟨fuel, rest, parsedNext, same.symm⟩

/-- The parse of the jump that ends a fast arm: `releasedFields j x c` accepts `jmp j' args` only
as the jump `jmp j x c` to the join point `j`, with no projection, at every fuel. -/
theorem releasedFields_jmp {j x c j' : FVarId} {fuel : Nat} {arguments : Array (Arg .impure)}
    {released : List (FVarId × Nat)}
    (parsed : releasedFields j x c fuel (.jmp j' arguments) = some released) :
    j' = j ∧ arguments.toList = [.fvar x, .fvar c] ∧ released = [] := by
  cases fuel with
  | zero => simp [releasedFields] at parsed
  | succ fuel =>
      simp only [releasedFields] at parsed
      split at parsed
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact ⟨hcond.1, hcond.2, (Option.some.inj parsed).symm⟩
      · simp at parsed

/-- `releasedTyped code`: the local of each leading `let u := v; dec u` of `code` has an object
type (`EmitC.Direct.isObjectType`), up to the first code of another shape, where it is `true`. -/
def releasedTyped : Code .impure → Bool
  | .let declaration (.dec _ _ _ _ _ next _) =>
      CertiLean.EmitC.Direct.isObjectType declaration.type && releasedTyped next
  | _ => true

end CertiLean.Source.Ownership

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace JumpStructuralEnvironment

/--
**The jump into `del token; rest`.** Under lexical entries anchored at `root`, a jump `jmp j ys` to
join points whose body is `del token; rest` has a counted simulation at the fact `fact` of the jump,
at any Clight tail, when binding the values of `ys` from a state with `fact` gives `bodyFact`
(`entry`), every heap object that `token` names at `bodyFact` is a counted constructor (`live`),
every deletion of the value of `token` from a state with `bodyFact` reaches `restFact`
(`transport`), `rest` emits no join point (`restJoins`), and `rest` has a counted simulation at
`restFact` from unanchored located entries at the Clight tail `[]`, under every continuation with
the call continuation of `executionContinuation` (`restRecursive`).
-/
theorem countedDeleteJumpRecursive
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    {fact bodyFact restFact : Runtime.State → Prop}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (deleteHeader :
      DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime projectionIds
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {clightTail : List Clight.Statement}
    {token : Param .impure}
    {rest : Code .impure}
    (body :
      ∀ {declaration : FunDecl .impure},
        sourceJoins fvarId = some declaration → declaration.value = .del token.fvarId rest)
    (entry :
      ∀ {declaration : FunDecl .impure},
        sourceJoins fvarId = some declaration →
          ∀ {state boundState : Runtime.State} {values : List Runtime.Value},
            fact state →
            EvalArgs (Runtime.model primitives) state arguments.toList values →
            bindParams (Runtime.model primitives) declaration.params.toList values state =
              some boundState →
            bodyFact boundState)
    (live :
      ∀ {source : Runtime.State}, bodyFact source →
        CertiLean.Runtime.DeleteLive token.fvarId source)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        bodyFact source → source.read token.fvarId = some value →
          CertiLean.Runtime.DeleteObject value source later → restFact later)
    (restJoins : Direct.emitJoinPoints directContext rest = .ok [])
    (restRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
            lowered functionContinuation bodyContinuation targetLocals rootAllocation reserved
            rootMemory sourceJoins sourceResult resultRelation headroom restFact rest) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.jmp fvarId arguments) clightTail
      root (entryPremises := [CountsReady headroom, fun _ sourceState _ => fact sourceState]) :=
  structural.countedJumpRecursive (bodyFact := bodyFact) argumentsEnvironment header entry
    fun {declaration} lookup {_} callContinuation_eq {_ _ _ _} bodyLowering => by
      have joins : Direct.emitJoinPoints directContext declaration.value = .ok [] := by
        rw [body lookup]
        simpa only [Direct.emitJoinPoints] using restJoins
      rw [bodyLowering.lowering.clightJoins_eq_nil joins, body lookup]
      exact
        CountedLocatedRecursiveWith.anchor
          (LocatedEntryRelation.countedDeleteRecursive includes decrementRefinement
            checkedProgramInput deleteHeader functionNames live transport
            (restRecursive callContinuation_eq))
          root

end JumpStructuralEnvironment

/-! ### The fast arm at the reuse cell -/

/-- `ResetCellFact frame owned cell pending state`: the state along the fast arm of a reset switch
whose token names the reuse cell `cell`, that is `ResetCellsFact` at the one cell `[cell]`. The
object at `cell` is present with the exclusive count `.singleThreaded 1`
(`ResetCellFact.exclusive`). The counts cover the values `pending` of the fields not yet released,
the values of the owned locals `owned` and the values `frame`, without the edges of `cell`
(`covers`, `State.CoversExcept [cell]`). The values of `owned` and `frame` own the count of `cell`
(`owners`, `State.CellsOwnedBy`) and point to present objects (`live`). The heap lies below `next`
(`below`), every object is uncounted or a single-threaded constructor (`cascade`), and every object
other than the one at `cell` has synchronous children that are tagged values or present objects
(`ResetCellFact.present`): a field of `cell` may name an object that its release freed. -/
abbrev ResetCellFact (frame : List CertiLean.Runtime.Value) (owned : List FVarId)
    (cell : CertiLean.Runtime.Address) (pending : List CertiLean.Runtime.Value)
    (state : CertiLean.Runtime.State) : Prop :=
  ResetCellsFact frame owned [cell] pending state

/-- The object at the reuse cell of `ResetCellFact` is present with the exclusive count
`.singleThreaded 1`, for every frame, list of owned locals, cell, list of pending fields and
state. -/
theorem ResetCellFact.exclusive {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cell : CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State} (holds : ResetCellFact frame owned cell pending state) :
    ∃ object, state.heap cell = some object ∧ object.header.references = .singleThreaded 1 :=
  ResetCellsFact.exclusive holds cell (List.mem_singleton_self cell)

/-- Under `ResetCellFact`, every object other than the one at the reuse cell has synchronous
children that are tagged values or present objects, for every frame, list of owned locals, cell,
list of pending fields and state. -/
theorem ResetCellFact.present {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cell : CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State} (holds : ResetCellFact frame owned cell pending state) :
    ∀ holder object, holder ≠ cell → state.heap holder = some object →
      ∃ children, object.payload.synchronousChildren? = some children ∧
        ∀ value ∈ children, CertiLean.Source.Ownership.Invariant.PresentValue state value :=
  fun holder object other lookup =>
    ResetCellsFact.present holds holder object (fun member => other (List.mem_singleton.mp member))
      lookup

/-- `ResetCellFact` from its facts at the one cell `cell`, for every frame, list of owned locals,
cell, list of pending fields and state. -/
theorem ResetCellFact.intro {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cell : CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State}
    (covers : state.CoversExcept [cell] (pending ++ (owned.filterMap state.read ++ frame)) [])
    (owners : state.CellsOwnedBy [cell] (owned.filterMap state.read ++ frame))
    (exclusive : ∃ object, state.heap cell = some object ∧
      object.header.references = .singleThreaded 1)
    (live : ∀ address,
      CertiLean.Runtime.Value.heap address ∈ owned.filterMap state.read ++ frame →
        (state.heap address).isSome)
    (below : state.HeapBelowNext) (cascade : state.CascadeHeap)
    (present : ∀ holder object, holder ≠ cell → state.heap holder = some object →
      ∃ children, object.payload.synchronousChildren? = some children ∧
        ∀ value ∈ children, CertiLean.Source.Ownership.Invariant.PresentValue state value) :
    ResetCellFact frame owned cell pending state :=
  ⟨covers, owners,
    fun other member => by
      rw [List.mem_singleton.mp member]
      exact exclusive,
    live, below, cascade,
    fun holder object other lookup =>
      present holder object (fun same => other (List.mem_singleton.mpr same)) lookup⟩

/-- Writing a local whose name no owned local has keeps the fast-arm fact, for every frame, list
of owned locals, cell, pending fields, state and value: the heap stays and so do the values of the
owned locals (`Source.Ownership.Invariant.filterMap_read_write`). -/
theorem ResetCellFact.write {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cell : CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State} {localId : FVarId} {value : CertiLean.Runtime.Value}
    (holds : ResetCellFact frame owned cell pending state)
    (fresh : ∀ other ∈ owned, other.name ≠ localId.name) :
    ResetCellFact frame owned cell pending (state.write localId value) :=
  ResetCellsFact.write (holds := holds) fresh

/-- **The entry of the fast arm.** When the first owned local `token` reads `.heap cell`, an object
of count 1 whose synchronous children `fields` are `dropped` and the values of the locals `kept` up
to order, the covered fact `CoveredFact frame (token :: owned)` gives the fast-arm fact at the reuse
cell `cell`, with `dropped` pending and `kept` owned in front of the token, for every frame, list of
owned locals, cell, split of the fields and state: `State.CoversExcept.toReuseCell` makes `cell` a
reuse cell whose edges the cover does not count, and the kept fields are present as children of the
cell. -/
theorem ResetCellFact.ofCoveredFact {frame : List CertiLean.Runtime.Value}
    {owned kept : List FVarId} {token : FVarId} {cell : CertiLean.Runtime.Address}
    {object : CertiLean.Runtime.HeapObject} {fields dropped : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State}
    (holds : CoveredFact frame (token :: owned) state)
    (read : state.read token = some (.heap cell))
    (lookup : state.heap cell = some object)
    (exclusive : object.header.references = .singleThreaded 1)
    (children : object.payload.synchronousChildren? = some fields)
    (split : fields.Perm (dropped ++ kept.filterMap state.read)) :
    ResetCellFact frame (kept ++ token :: owned) cell dropped state :=
  (ResetCellsFact.nil_iff.mpr holds).moveCell read lookup exclusive children split
    List.not_mem_nil

/-- **The first pending field is ready.** On the fast arm at the reuse cell `cell`, a local
`objectId` that reads the first pending field `value` is ready for its final `dec` outside the cell
(`DecrementReady objectId state [cell]`), for every frame, list of owned locals, cell, pending
fields and state: when `value` names an object, `DecrementReady.of_coversExcept` with the other
pending fields and the owned values as roots; otherwise no object is decremented. -/
theorem ResetCellFact.decrementReady {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {cell : CertiLean.Runtime.Address}
    {value : CertiLean.Runtime.Value} {pending : List CertiLean.Runtime.Value}
    {objectId : FVarId} {state : CertiLean.Runtime.State}
    (holds : ResetCellFact frame owned cell (value :: pending) state)
    (read : state.read objectId = some value) :
    DecrementReady objectId state (cells := [cell]) :=
  ResetCellsFact.decrementReady (holds := holds) read

/-- **The release of the first pending field.** A counted `dec` (count 1, not persistent, no known
object count) of the first pending field keeps the fast-arm fact for the other pending fields, for
every frame, list of owned locals, reuse cell, list of pending fields and pair of states: the
release keeps the cover outside the cell and the cell itself
(`State.CoversExcept.referenceDecrement`), every owned value present
(`SynchronousRelease.heap_isSome_of_coversExcept`) and the children of every object outside the
cell present (`SynchronousRelease.childrenPresent_outside`). -/
theorem ResetCellFact.referenceDecrement {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {cell : CertiLean.Runtime.Address}
    {value : CertiLean.Runtime.Value} {pending : List CertiLean.Runtime.Value}
    {state later : CertiLean.Runtime.State} {check : Bool}
    (holds : ResetCellFact frame owned cell (value :: pending) state)
    (decrement : CertiLean.Runtime.ReferenceDecrement value 1 check false none state later) :
    ResetCellFact frame owned cell pending later :=
  ResetCellsFact.referenceDecrement (holds := holds) decrement

/-- **`del` of the token at the reuse cell.** On the fast arm at the reuse cell `cell` with no
pending field, when the first owned local `token` reads `.heap cell`, the deletion of `.heap cell`
(`DeleteObject`, the effect of `lean_del_object`) reaches the covered fact `CoveredFact frame owned`
of the other owned locals, for every frame, list of owned locals, cell and state:
`ResetCellsFact.deleteObject` at `[cell]`, whose result at no cell is `CoveredFact`
(`ResetCellsFact.nil_iff`). -/
theorem ResetCellFact.deleteObject {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {token : FVarId} {cell : CertiLean.Runtime.Address}
    {state later : CertiLean.Runtime.State}
    (holds : ResetCellFact frame (token :: owned) cell [] state)
    (read : state.read token = some (.heap cell))
    (delete : CertiLean.Runtime.DeleteObject (.heap cell) state later) :
    CoveredFact frame owned later :=
  ResetCellsFact.nil_iff.mp (ResetCellsFact.deleteObject (holds := holds) read delete
    List.not_mem_nil)

/-- The release of the first pending field leaves the object at the reuse cell as it was, for
every frame, list of owned locals, cell, list of pending fields and pair of states
(`State.CoversExcept.referenceDecrement`). -/
theorem ResetCellFact.heap_cell_of_referenceDecrement {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {cell : CertiLean.Runtime.Address}
    {value : CertiLean.Runtime.Value} {pending : List CertiLean.Runtime.Value}
    {state later : CertiLean.Runtime.State} {check : Bool}
    (holds : ResetCellFact frame owned cell (value :: pending) state)
    (decrement : CertiLean.Runtime.ReferenceDecrement value 1 check false none state later) :
    later.heap cell = state.heap cell :=
  ResetCellsFact.heap_cell_of_referenceDecrement (holds := holds) decrement
    (List.mem_singleton_self cell)

/-- `ResetArmCellsFact frame owned x cells cell fields j c code state`: the state at the code `code`
of a fast arm of the reset switch on `x` before the join point `j`, with the reuse cells `cells` of
enclosing reset blocks open. The code parses as a fast arm (`releasedFields j x c`) with the
projections `released`, each projected local has an object type (`releasedTyped`); `x` reads the
reuse cell `cell`, a constructor with the object fields `fields`; no projected local has the name
of `x` or of an owned local; and `ResetCellsFact` holds at `cell :: cells` with the fields at the
indices of `released` pending, in order. -/
def ResetArmCellsFact (frame : List CertiLean.Runtime.Value) (owned : List FVarId) (x : FVarId)
    (cells : List CertiLean.Runtime.Address) (cell : CertiLean.Runtime.Address)
    (fields : List CertiLean.Runtime.Value) (j c : FVarId) (code : Code .impure)
    (state : CertiLean.Runtime.State) : Prop :=
  ∃ fuel released, Source.Ownership.releasedFields j x c fuel code = some released ∧
    Source.Ownership.releasedTyped code = true ∧ state.read x = some (.heap cell) ∧
    (∃ object usizeFields scalarBytes, state.heap cell = some object ∧
      object.payload = .constructor fields usizeFields scalarBytes) ∧
    (∀ pair ∈ released, x.name ≠ pair.1.name ∧ ∀ other ∈ owned, other.name ≠ pair.1.name) ∧
    ResetCellsFact frame owned (cell :: cells) (released.filterMap fun pair => fields[pair.2]?)
      state

/-- The parse, the cell and `ResetCellsFact` at a `let u := oproj[i] x; dec u` of a fast arm with
the reuse cells `cells` open, after the projection: the projected value is the field `i` of the
cell, the first pending field, and the fact holds at the state that binds `u` to it, for every
frame, list of owned locals, list of open cells, cell, list of fields and state. -/
theorem ResetArmCellsFact.projection {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {x j c : FVarId} {cells : List CertiLean.Runtime.Address}
    {cell : CertiLean.Runtime.Address} {fields : List CertiLean.Runtime.Value}
    {declaration : LetDecl .impure} {index : Nat} {next : Code .impure}
    {source : CertiLean.Runtime.State} {object result : CertiLean.Runtime.Value}
    (value : declaration.value = .oproj index x)
    (holds : ResetArmCellsFact frame owned x cells cell fields j c
      (.let declaration (.dec declaration.fvarId 1 true false none next)) source)
    (read : source.read x = some object)
    (projection : CertiLean.Runtime.ObjectProjection index object source source result) :
    ∃ fuel rest, Source.Ownership.releasedFields j x c fuel next = some rest ∧
      source.read x = some (.heap cell) ∧
      (∃ cellObject usizeFields scalarBytes, source.heap cell = some cellObject ∧
        cellObject.payload = .constructor fields usizeFields scalarBytes) ∧
      x.name ≠ declaration.fvarId.name ∧
      (∀ pair ∈ rest, x.name ≠ pair.1.name ∧ ∀ other ∈ owned, other.name ≠ pair.1.name) ∧
      ResetCellsFact frame owned (cell :: cells)
        (result :: rest.filterMap fun pair => fields[pair.2]?)
        (source.write declaration.fvarId result) := by
  obtain ⟨fuel, released, parsed, -, readCell, ⟨cellObject, usizeFields, scalarBytes, lookup,
    payload⟩, fresh, cellFact⟩ := holds
  obtain ⟨fuel', rest, parsedNext, rfl⟩ := Source.Ownership.releasedFields_pair value parsed
  rw [readCell] at read
  cases read
  cases projection with
  | constructor hlookup hpayload hfield =>
      rw [Option.some.inj (hlookup.symm.trans lookup), payload] at hpayload
      obtain ⟨sameFields, -, -⟩ := CertiLean.Runtime.Payload.constructor.inj hpayload
      rw [← sameFields] at hfield
      have pending : (((declaration.fvarId, index) :: rest).filterMap
          fun pair => fields[pair.2]?) = result :: rest.filterMap fun pair => fields[pair.2]? :=
        List.filterMap_cons_some hfield
      rw [pending] at cellFact
      obtain ⟨xFresh, ownedFresh⟩ := fresh _ List.mem_cons_self
      exact ⟨fuel', rest, parsedNext, readCell, ⟨cellObject, usizeFields, scalarBytes, lookup,
        payload⟩, xFresh, fun pair member => fresh pair (List.mem_cons_of_mem _ member),
        cellFact.write ownedFresh⟩


/-- **The projected field is ready.** At a `let u := oproj[i] x; dec u` of a fast arm with the
reuse cells `cells` open, the local `u` bound to the field `i` of the reuse cell is ready for its
final `dec` outside the cells `cell :: cells`, for every frame, list of owned locals, list of open
cells, cell, list of fields and state (`ResetCellsFact.decrementReady`). -/
theorem ResetArmCellsFact.decrementReady {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {x j c : FVarId} {cells : List CertiLean.Runtime.Address}
    {cell : CertiLean.Runtime.Address} {fields : List CertiLean.Runtime.Value}
    {declaration : LetDecl .impure} {index : Nat} {next : Code .impure}
    {source : CertiLean.Runtime.State} {object result : CertiLean.Runtime.Value}
    (value : declaration.value = .oproj index x)
    (holds : ResetArmCellsFact frame owned x cells cell fields j c
      (.let declaration (.dec declaration.fvarId 1 true false none next)) source)
    (read : source.read x = some object)
    (projection : CertiLean.Runtime.ObjectProjection index object source source result) :
    DecrementReady declaration.fvarId (source.write declaration.fvarId result)
      (cells := cell :: cells) := by
  obtain ⟨_, _, _, _, _, _, _, cellFact⟩ := holds.projection value read projection
  exact cellFact.decrementReady (by rw [CertiLean.Runtime.State.read_write]; simp)

/-- **The released field.** At a `let u := oproj[i] x; dec u` of a fast arm with the reuse cells
`cells` open, the counted `dec u` of the field `i` of the reuse cell reaches the fact of the code
after it, for every frame, list of owned locals, list of open cells, cell, list of fields and pair
of states: the release keeps `ResetCellsFact` for the other pending fields
(`ResetCellsFact.referenceDecrement`), the value of `x` and the cell
(`ResetCellsFact.heap_cell_of_referenceDecrement`). -/
theorem ResetArmCellsFact.referenceDecrement {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {x j c : FVarId} {cells : List CertiLean.Runtime.Address}
    {cell : CertiLean.Runtime.Address} {fields : List CertiLean.Runtime.Value}
    {declaration : LetDecl .impure} {index : Nat} {next : Code .impure}
    {source later : CertiLean.Runtime.State} {object result : CertiLean.Runtime.Value}
    (value : declaration.value = .oproj index x)
    (holds : ResetArmCellsFact frame owned x cells cell fields j c
      (.let declaration (.dec declaration.fvarId 1 true false none next)) source)
    (read : source.read x = some object)
    (projection : CertiLean.Runtime.ObjectProjection index object source source result)
    (decrement : CertiLean.Runtime.ReferenceDecrement result 1 true false none
      (source.write declaration.fvarId result) later) :
    ResetArmCellsFact frame owned x cells cell fields j c next later := by
  have typedNext : Source.Ownership.releasedTyped next = true := by
    obtain ⟨_, _, _, typed, -⟩ := holds
    simp only [Source.Ownership.releasedTyped, Bool.and_eq_true] at typed
    exact typed.2
  obtain ⟨fuel, rest, parsedNext, readCell, ⟨cellObject, usizeFields, scalarBytes, lookup,
    payload⟩, xFresh, fresh, cellFact⟩ := holds.projection value read projection
  have readLater : later.read x = some (.heap cell) := by
    rw [decrement.preserves_read,
      CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ xFresh]
    exact readCell
  have cellLater : later.heap cell = some cellObject :=
    (cellFact.heap_cell_of_referenceDecrement decrement List.mem_cons_self).trans lookup
  exact ⟨fuel, rest, parsedNext, typedNext, readLater, ⟨cellObject, usizeFields, scalarBytes,
    cellLater, payload⟩, fresh, cellFact.referenceDecrement decrement⟩

/-- **The projected local is an object.** At a `let u := v; dec u` of a fast arm with the reuse
cells `cells` open, `u` has an object type, for every frame, list of owned locals, list of open
cells, cell, list of fields and state (`releasedTyped`). -/
theorem ResetArmCellsFact.objectType {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {x j c : FVarId} {cells : List CertiLean.Runtime.Address}
    {cell : CertiLean.Runtime.Address} {fields : List CertiLean.Runtime.Value}
    {declaration : LetDecl .impure} {next : Code .impure} {source : CertiLean.Runtime.State}
    (holds : ResetArmCellsFact frame owned x cells cell fields j c
      (.let declaration (.dec declaration.fvarId 1 true false none next)) source) :
    Direct.isObjectType declaration.type = true := by
  obtain ⟨_, _, _, typed, -⟩ := holds
  simp only [Source.Ownership.releasedTyped, Bool.and_eq_true] at typed
  exact typed.1

/-- **The entry of a fast arm inside an open reuse cell.** With the reuse cells `cells` open and
no pending field, when the local `x` reads `.heap cell`, a constructor of count 1 outside `cells`
whose object fields `fields` are, up to order, the fields at the indices that the fast arm `code`
projects and the values of the locals `kept`, the arm has `ResetArmCellsFact` with the owned
locals `kept ++ x :: owned`, for every frame, pair of lists of owned locals, list of open cells,
cell, list of fields, arm and state, when every projected local has an object type and none has
the name of `x` or of an owned local (`ResetCellsFact.moveCell`). -/
theorem ResetArmCellsFact.ofCellsFact {frame : List CertiLean.Runtime.Value}
    {owned kept : List FVarId} {x j c : FVarId} {cells : List CertiLean.Runtime.Address}
    {cell : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject}
    {fields : List CertiLean.Runtime.Value} {usizeFields : List UInt64}
    {scalarBytes : List UInt8} {fuel : Nat} {code : Code .impure}
    {released : List (FVarId × Nat)} {state : CertiLean.Runtime.State}
    (holds : ResetCellsFact frame (x :: owned) cells [] state)
    (read : state.read x = some (.heap cell))
    (lookup : state.heap cell = some object)
    (exclusive : object.header.references = .singleThreaded 1)
    (payload : object.payload = .constructor fields usizeFields scalarBytes)
    (parsed : Source.Ownership.releasedFields j x c fuel code = some released)
    (typed : Source.Ownership.releasedTyped code = true)
    (fresh : ∀ pair ∈ released,
      x.name ≠ pair.1.name ∧ ∀ other ∈ kept ++ x :: owned, other.name ≠ pair.1.name)
    (split : fields.Perm
      (released.filterMap (fun pair => fields[pair.2]?) ++ kept.filterMap state.read))
    (outside : cell ∉ cells) :
    ResetArmCellsFact frame (kept ++ x :: owned) x cells cell fields j c code state :=
  ⟨fuel, released, parsed, typed, read, ⟨object, usizeFields, scalarBytes, lookup, payload⟩, fresh,
    holds.moveCell read lookup exclusive (by rw [payload] <;> rfl) split outside⟩

/-- **The entry of a fast arm after `isShared` inside an open reuse cell.** With the reuse cells
`cells` open and no pending field, when the local `x` reads `.heap cell` outside `cells` and every
object that `x` names is a constructor of count 1 (`ExclusiveLive x`), the fast arm has
`ResetArmCellsFact` at the object fields of the cell, for every frame, pair of lists of owned
locals, list of open cells, cell, arm and state, when those fields are, up to order, the fields at
the indices that the arm projects and the values of the locals `kept` (`split`) and every
projected local has an object type and none has the name of `x` or of an owned local
(`ResetArmCellsFact.ofCellsFact`). -/
theorem ResetArmCellsFact.of_exclusiveLive {frame : List CertiLean.Runtime.Value}
    {owned kept : List FVarId} {x j c : FVarId} {cells : List CertiLean.Runtime.Address}
    {cell : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject} {fuel : Nat}
    {code : Code .impure} {released : List (FVarId × Nat)} {state : CertiLean.Runtime.State}
    (holds : ResetCellsFact frame (x :: owned) cells [] state)
    (exclusive : CertiLean.Runtime.ExclusiveLive x state)
    (read : state.read x = some (.heap cell))
    (lookup : state.heap cell = some object)
    (parsed : Source.Ownership.releasedFields j x c fuel code = some released)
    (typed : Source.Ownership.releasedTyped code = true)
    (fresh : ∀ pair ∈ released,
      x.name ≠ pair.1.name ∧ ∀ other ∈ kept ++ x :: owned, other.name ≠ pair.1.name)
    (split : ∀ {fields : List CertiLean.Runtime.Value} {usizeFields : List UInt64}
      {scalarBytes : List UInt8}, object.payload = .constructor fields usizeFields scalarBytes →
        fields.Perm
          (released.filterMap (fun pair => fields[pair.2]?) ++ kept.filterMap state.read))
    (outside : cell ∉ cells) :
    ∃ fields, ResetArmCellsFact frame (kept ++ x :: owned) x cells cell fields j c code state := by
  obtain ⟨single, fields, usizeFields, scalarBytes, payload⟩ := exclusive read lookup
  exact ⟨fields, ResetArmCellsFact.ofCellsFact holds read lookup single payload parsed typed fresh
    (split payload) outside⟩

/-- `ResetArmFact frame owned x cell fields j c code state`: the state at the code `code` of a fast
arm of the reset switch on `x` before the join point `j`, with no reuse cell of an enclosing reset
block open: `ResetArmCellsFact` at no open cell. The code parses as a fast arm
(`releasedFields j x c`) with the projections `released`, each projected local has an object type
(`releasedTyped`); `x` reads the reuse cell `cell`, a constructor with the object fields `fields`;
no projected local has the name of `x` or of an owned local; and the fast-arm fact `ResetCellFact`
holds with the fields at the indices of `released` pending, in order. -/
abbrev ResetArmFact (frame : List CertiLean.Runtime.Value) (owned : List FVarId) (x : FVarId)
    (cell : CertiLean.Runtime.Address) (fields : List CertiLean.Runtime.Value) (j c : FVarId)
    (code : Code .impure) (state : CertiLean.Runtime.State) : Prop :=
  ResetArmCellsFact frame owned x [] cell fields j c code state

/-- The parse, the cell and the fast-arm fact at a `let u := oproj[i] x; dec u` of a fast arm, after
the projection: the projected value is the field `i` of the cell, the first pending field, and the
fact holds at the state that binds `u` to it, for every frame, list of owned locals, cell, list of
fields and state: `ResetArmCellsFact.projection` with no enclosing open cell. -/
theorem ResetArmFact.projection {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {x j c : FVarId} {cell : CertiLean.Runtime.Address}
    {fields : List CertiLean.Runtime.Value} {declaration : LetDecl .impure} {index : Nat}
    {next : Code .impure} {source : CertiLean.Runtime.State}
    {object result : CertiLean.Runtime.Value}
    (value : declaration.value = .oproj index x)
    (holds : ResetArmFact frame owned x cell fields j c
      (.let declaration (.dec declaration.fvarId 1 true false none next)) source)
    (read : source.read x = some object)
    (projection : CertiLean.Runtime.ObjectProjection index object source source result) :
    ∃ fuel rest, Source.Ownership.releasedFields j x c fuel next = some rest ∧
      source.read x = some (.heap cell) ∧
      (∃ cellObject usizeFields scalarBytes, source.heap cell = some cellObject ∧
        cellObject.payload = .constructor fields usizeFields scalarBytes) ∧
      x.name ≠ declaration.fvarId.name ∧
      (∀ pair ∈ rest, x.name ≠ pair.1.name ∧ ∀ other ∈ owned, other.name ≠ pair.1.name) ∧
      ResetCellFact frame owned cell (result :: rest.filterMap fun pair => fields[pair.2]?)
        (source.write declaration.fvarId result) :=
  ResetArmCellsFact.projection (holds := holds) value read projection

/-- **The projected field is ready.** At a `let u := oproj[i] x; dec u` of a fast arm, the local
`u` bound to the field `i` of the reuse cell is ready for its final `dec` outside the cell, for
every frame, list of owned locals, cell, list of fields and state:
`ResetArmCellsFact.decrementReady` with no enclosing open cell. -/
theorem ResetArmFact.decrementReady {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {x j c : FVarId} {cell : CertiLean.Runtime.Address}
    {fields : List CertiLean.Runtime.Value} {declaration : LetDecl .impure} {index : Nat}
    {next : Code .impure} {source : CertiLean.Runtime.State}
    {object result : CertiLean.Runtime.Value}
    (value : declaration.value = .oproj index x)
    (holds : ResetArmFact frame owned x cell fields j c
      (.let declaration (.dec declaration.fvarId 1 true false none next)) source)
    (read : source.read x = some object)
    (projection : CertiLean.Runtime.ObjectProjection index object source source result) :
    DecrementReady declaration.fvarId (source.write declaration.fvarId result)
      (cells := [cell]) :=
  ResetArmCellsFact.decrementReady (holds := holds) value read projection

/-- **The released field.** At a `let u := oproj[i] x; dec u` of a fast arm, the counted `dec u`
of the field `i` of the reuse cell reaches the fact of the code after it, for every frame, list of
owned locals, cell, list of fields and pair of states: the release keeps the fast-arm fact for the
other pending fields, the value of `x` and the cell: `ResetArmCellsFact.referenceDecrement` with
no enclosing open cell. -/
theorem ResetArmFact.referenceDecrement {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {x j c : FVarId} {cell : CertiLean.Runtime.Address}
    {fields : List CertiLean.Runtime.Value} {declaration : LetDecl .impure} {index : Nat}
    {next : Code .impure} {source later : CertiLean.Runtime.State}
    {object result : CertiLean.Runtime.Value}
    (value : declaration.value = .oproj index x)
    (holds : ResetArmFact frame owned x cell fields j c
      (.let declaration (.dec declaration.fvarId 1 true false none next)) source)
    (read : source.read x = some object)
    (projection : CertiLean.Runtime.ObjectProjection index object source source result)
    (decrement : CertiLean.Runtime.ReferenceDecrement result 1 true false none
      (source.write declaration.fvarId result) later) :
    ResetArmFact frame owned x cell fields j c next later :=
  ResetArmCellsFact.referenceDecrement (holds := holds) value read projection decrement

/-- **The projected local is an object.** At a `let u := v; dec u` of a fast arm, `u` has an
object type, for every frame, list of owned locals, cell, list of fields and state
(`ResetArmCellsFact.objectType`). -/
theorem ResetArmFact.objectType {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {x j c : FVarId} {cell : CertiLean.Runtime.Address}
    {fields : List CertiLean.Runtime.Value} {declaration : LetDecl .impure}
    {next : Code .impure} {source : CertiLean.Runtime.State}
    (holds : ResetArmFact frame owned x cell fields j c
      (.let declaration (.dec declaration.fvarId 1 true false none next)) source) :
    Direct.isObjectType declaration.type = true :=
  ResetArmCellsFact.objectType (holds := holds)

/-- The fast-arm fact depends on the owned locals only through their values up to order, for every
frame, pair of lists of owned locals, cell, list of pending fields and state: `ResetCellsFact.perm`
at `[cell]`. -/
theorem ResetCellFact.perm {frame : List CertiLean.Runtime.Value} {owned owned' : List FVarId}
    {cell : CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State}
    (holds : ResetCellFact frame owned cell pending state)
    (perm : (owned.filterMap state.read).Perm (owned'.filterMap state.read)) :
    ResetCellFact frame owned' cell pending state :=
  ResetCellsFact.perm (holds := holds) perm

/-- On the fast arm at the reuse cell `cell`, a local that reads `.heap cell` names a counted
constructor (`DeleteLive`), for every frame, list of owned locals, cell, list of pending fields
and state: `ResetCellsFact.deleteLive` at `[cell]`. -/
theorem ResetCellFact.deleteLive {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cell : CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State} {token : FVarId}
    (holds : ResetCellFact frame owned cell pending state)
    (read : state.read token = some (.heap cell)) :
    CertiLean.Runtime.DeleteLive token state :=
  ResetCellsFact.deleteLive (holds := holds) (List.mem_singleton_self cell) read

/-- **The entry of a fast arm.** When the local `x` reads `.heap cell`, a constructor of count 1
whose object fields `fields` are, up to order, the fields at the indices that the fast arm `code`
projects (`releasedFields j x c`) and the values of the locals `kept`, the covered fact
`CoveredFact frame (x :: owned)` gives the fact `ResetArmFact` of the arm with the owned locals
`kept ++ x :: owned`, for every frame, pair of lists of owned locals, cell, list of fields, arm and
state, when every projected local has an object type and none has the name of `x` or of an owned
local: `ResetArmCellsFact.ofCellsFact` with no open cell (`ResetCellsFact.nil_iff`). -/
theorem ResetArmFact.ofCoveredFact {frame : List CertiLean.Runtime.Value}
    {owned kept : List FVarId} {x j c : FVarId} {cell : CertiLean.Runtime.Address}
    {object : CertiLean.Runtime.HeapObject} {fields : List CertiLean.Runtime.Value}
    {usizeFields : List UInt64} {scalarBytes : List UInt8} {fuel : Nat} {code : Code .impure}
    {released : List (FVarId × Nat)} {state : CertiLean.Runtime.State}
    (holds : CoveredFact frame (x :: owned) state)
    (read : state.read x = some (.heap cell))
    (lookup : state.heap cell = some object)
    (exclusive : object.header.references = .singleThreaded 1)
    (payload : object.payload = .constructor fields usizeFields scalarBytes)
    (parsed : Source.Ownership.releasedFields j x c fuel code = some released)
    (typed : Source.Ownership.releasedTyped code = true)
    (fresh : ∀ pair ∈ released,
      x.name ≠ pair.1.name ∧ ∀ other ∈ kept ++ x :: owned, other.name ≠ pair.1.name)
    (split : fields.Perm
      (released.filterMap (fun pair => fields[pair.2]?) ++ kept.filterMap state.read)) :
    ResetArmFact frame (kept ++ x :: owned) x cell fields j c code state :=
  ResetArmCellsFact.ofCellsFact (ResetCellsFact.nil_iff.mpr holds) read lookup exclusive payload
    parsed typed fresh split List.not_mem_nil

/-- **The entry of a fast arm after `isShared`.** When the local `x` reads `.heap cell`, a present
object, and every object that `x` names is a constructor of count 1 (`ExclusiveLive x`, the fact
of the arm that only the answer `0` of `isShared x` selects), the covered fact
`CoveredFact frame (x :: owned)` gives the fast-arm fact `ResetArmFact` at the object fields of
the cell, for every frame, pair of lists of owned locals, cell, arm and state, when those fields
are, up to order, the fields at the indices that the arm projects and the values of the locals
`kept` (`split`) and every projected local has an object type and none has the name of `x` or of
an owned local: `ResetArmCellsFact.of_exclusiveLive` with no open cell. -/
theorem ResetArmFact.of_exclusiveLive {frame : List CertiLean.Runtime.Value}
    {owned kept : List FVarId} {x j c : FVarId} {cell : CertiLean.Runtime.Address}
    {object : CertiLean.Runtime.HeapObject} {fuel : Nat} {code : Code .impure}
    {released : List (FVarId × Nat)} {state : CertiLean.Runtime.State}
    (holds : CoveredFact frame (x :: owned) state)
    (exclusive : CertiLean.Runtime.ExclusiveLive x state)
    (read : state.read x = some (.heap cell))
    (lookup : state.heap cell = some object)
    (parsed : Source.Ownership.releasedFields j x c fuel code = some released)
    (typed : Source.Ownership.releasedTyped code = true)
    (fresh : ∀ pair ∈ released,
      x.name ≠ pair.1.name ∧ ∀ other ∈ kept ++ x :: owned, other.name ≠ pair.1.name)
    (split : ∀ {fields : List CertiLean.Runtime.Value} {usizeFields : List UInt64}
      {scalarBytes : List UInt8}, object.payload = .constructor fields usizeFields scalarBytes →
        fields.Perm
          (released.filterMap (fun pair => fields[pair.2]?) ++ kept.filterMap state.read)) :
    ∃ fields, ResetArmFact frame (kept ++ x :: owned) x cell fields j c code state :=
  ResetArmCellsFact.of_exclusiveLive (ResetCellsFact.nil_iff.mpr holds) exclusive read lookup
    parsed typed fresh split List.not_mem_nil

/-- Evaluating the two free-variable arguments `[first, second]` gives two values, the first one
read from `first`. -/
private theorem evalArgs_pair {rt : RuntimeModel} {state : rt.State} {first second : FVarId}
    {values : List rt.Value} (evaluated : EvalArgs rt state [.fvar first, .fvar second] values) :
    ∃ firstValue secondValue, values = [firstValue, secondValue] ∧
      rt.read state first = some firstValue := by
  cases evaluated with
  | cons head tail =>
      cases tail with
      | cons _ last =>
          cases last
          exact ⟨_, _, rfl, EvalArg.fvar_read head⟩

/-- **The jump into the join point inside an open reuse cell.** At the jump `jmp j x c` that ends
a fast arm with the reuse cells `cells` open, binding the values of `x` and `c` to the parameters
`token` and `flag` of `j` gives `ResetCellsFact` at `cell :: cells` with no pending field at the
owned locals `token :: (kept ++ owned)`, `token` reads the reuse cell, and the cell still holds the
constructor with the fields `fields`, for every frame, pair of lists of owned locals, list of open
cells, cell, list of fields, list of values and pair of states, when the names of `token` and
`flag` differ from each other and from the owned locals: `x` hands its reference to the cell to
`token` (`ResetCellsFact.perm`), and binding keeps the heap. -/
theorem ResetArmCellsFact.bindJump {primitives : Runtime.Primitives}
    {frame : List CertiLean.Runtime.Value} {owned kept : List FVarId} {x j c : FVarId}
    {cells : List CertiLean.Runtime.Address} {cell : CertiLean.Runtime.Address}
    {fields : List CertiLean.Runtime.Value}
    {arguments : Array (Arg .impure)} {token flag : Param .impure}
    {state boundState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
    (holds : ResetArmCellsFact frame (kept ++ x :: owned) x cells cell fields j c (.jmp j arguments)
      state)
    (tokenFresh : ∀ other ∈ kept ++ x :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ kept ++ x :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (evaluated : EvalArgs (Runtime.model primitives) state arguments.toList values)
    (bound : bindParams (Runtime.model primitives) [token, flag] values state = some boundState) :
    ResetCellsFact frame (token.fvarId :: (kept ++ owned)) (cell :: cells) [] boundState ∧
      boundState.read token.fvarId = some (.heap cell) ∧
      ∃ object usizeFields scalarBytes, boundState.heap cell = some object ∧
        object.payload = .constructor fields usizeFields scalarBytes := by
  obtain ⟨fuel, released, parsed, -, readX, payload, -, cellFact⟩ := holds
  obtain ⟨-, arguments_eq, rfl⟩ := Source.Ownership.releasedFields_jmp parsed
  rw [arguments_eq] at evaluated
  obtain ⟨tokenValue, flagValue, rfl, readFirst⟩ :
      ∃ tokenValue flagValue : CertiLean.Runtime.Value, values = [tokenValue, flagValue] ∧
        state.read x = some tokenValue := evalArgs_pair evaluated
  obtain rfl : tokenValue = .heap cell :=
    Option.some.inj (readFirst.symm.trans readX)
  obtain rfl : (state.write token.fvarId (.heap cell)).write flag.fvarId flagValue =
      boundState := Option.some.inj bound
  have readToken : ((state.write token.fvarId (.heap cell)).write flag.fvarId
      flagValue).read token.fvarId = some (.heap cell) := by
    rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ distinct,
      CertiLean.Runtime.State.read_write]
    simp
  have xMember : x ∈ kept ++ x :: owned :=
    List.mem_append_right kept List.mem_cons_self
  have readXBound : ((state.write token.fvarId (.heap cell)).write flag.fvarId
      flagValue).read x = some (.heap cell) := by
    rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _
        (flagFresh x xMember),
      CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _
        (tokenFresh x xMember)]
    exact readX
  have written := (cellFact.write (value := .heap cell) tokenFresh).write
    (value := flagValue) flagFresh
  refine ⟨written.perm ?_, readToken, payload⟩
  rw [List.filterMap_append, List.filterMap_cons_some readXBound,
    List.filterMap_cons_some readToken, List.filterMap_append]
  exact List.perm_middle

/-- **The jump into the join point.** At the jump `jmp j x c` that ends a fast arm, binding the
values of `x` and `c` to the parameters `token` and `flag` of `j` gives the fast-arm fact with no
pending field at the owned locals `token :: (kept ++ owned)`, `token` reads the reuse cell, and the
cell still holds the constructor with the fields `fields`, for every frame, pair of lists of owned
locals, cell, list of fields, list of values and pair of states, when the names of `token` and
`flag` differ from each other and from the owned locals: `ResetArmCellsFact.bindJump` with no
enclosing open cell. -/
theorem ResetArmFact.bindJump {primitives : Runtime.Primitives}
    {frame : List CertiLean.Runtime.Value} {owned kept : List FVarId} {x j c : FVarId}
    {cell : CertiLean.Runtime.Address} {fields : List CertiLean.Runtime.Value}
    {arguments : Array (Arg .impure)} {token flag : Param .impure}
    {state boundState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
    (holds : ResetArmFact frame (kept ++ x :: owned) x cell fields j c (.jmp j arguments) state)
    (tokenFresh : ∀ other ∈ kept ++ x :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ kept ++ x :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (evaluated : EvalArgs (Runtime.model primitives) state arguments.toList values)
    (bound : bindParams (Runtime.model primitives) [token, flag] values state = some boundState) :
    ResetCellFact frame (token.fvarId :: (kept ++ owned)) cell [] boundState ∧
      boundState.read token.fvarId = some (.heap cell) ∧
      ∃ object usizeFields scalarBytes, boundState.heap cell = some object ∧
        object.payload = .constructor fields usizeFields scalarBytes :=
  ResetArmCellsFact.bindJump (holds := holds) tokenFresh flagFresh distinct evaluated bound

/-- Evaluating the arguments `[◾, second]` gives the erased value and one more value. -/
private theorem evalArgs_erased_pair {rt : RuntimeModel} {state : rt.State} {second : FVarId}
    {values : List rt.Value} (evaluated : EvalArgs rt state [.erased, .fvar second] values) :
    ∃ secondValue, values = [rt.erased, secondValue] := by
  cases evaluated with
  | cons head tail =>
      cases tail with
      | cons _ last =>
          cases last
          cases head
          exact ⟨_, rfl⟩

/-- **The jump into the join point from a slow arm inside open reuse cells.** At a jump
`jmp j ◾ c`, binding the erased value and the value of `c` to the parameters `token` and `flag` of
`j` keeps `ResetCellsFact` of the owned locals, and `token` reads the erased value, for every frame,
list of owned locals, list of open cells, list of pending values, list of values and pair of
states, when the names of `token` and `flag` differ from each other and from the owned locals
(`ResetCellsFact.write`). -/
theorem ResetCellsFact.bindErasedJump {primitives : Runtime.Primitives}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cells : List CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {c : FVarId} {arguments : Array (Arg .impure)} {token flag : Param .impure}
    {state boundState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
    (holds : ResetCellsFact frame owned cells pending state)
    (shape : arguments.toList = [.erased, .fvar c])
    (tokenFresh : ∀ other ∈ owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (evaluated : EvalArgs (Runtime.model primitives) state arguments.toList values)
    (bound :
      CertiLean.bindParams (Runtime.model primitives) [token, flag] values state =
        some boundState) :
    ResetCellsFact frame owned cells pending boundState ∧
      boundState.read token.fvarId = some CertiLean.Runtime.Value.erased := by
  rw [shape] at evaluated
  obtain ⟨flagValue, rfl⟩ :
      ∃ flagValue : CertiLean.Runtime.Value,
        values = [CertiLean.Runtime.Value.erased, flagValue] :=
    evalArgs_erased_pair evaluated
  obtain rfl : (state.write token.fvarId CertiLean.Runtime.Value.erased).write flag.fvarId
      flagValue = boundState := Option.some.inj bound
  refine ⟨((holds.write (value := CertiLean.Runtime.Value.erased) tokenFresh).write
    (value := flagValue) flagFresh), ?_⟩
  rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ distinct,
    CertiLean.Runtime.State.read_write]
  simp

/-- **The jump into the join point from the slow arm.** At a jump `jmp j ◾ c`, binding the erased
value and the value of `c` to the parameters `token` and `flag` of `j` keeps the covered fact of
the owned locals, and `token` reads the erased value, for every frame, list of owned locals, list
of values and pair of states, when the names of `token` and `flag` differ from each other and from
the owned locals: `ResetCellsFact.bindErasedJump` with no open cell. -/
theorem CoveredFact.bindErasedJump {primitives : Runtime.Primitives}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {c : FVarId}
    {arguments : Array (Arg .impure)} {token flag : Param .impure}
    {state boundState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
    (holds : CoveredFact frame owned state)
    (shape : arguments.toList = [.erased, .fvar c])
    (tokenFresh : ∀ other ∈ owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (evaluated : EvalArgs (Runtime.model primitives) state arguments.toList values)
    (bound :
      CertiLean.bindParams (Runtime.model primitives) [token, flag] values state =
        some boundState) :
    CoveredFact frame owned boundState ∧
      boundState.read token.fvarId = some CertiLean.Runtime.Value.erased := by
  obtain ⟨fact, read⟩ := (ResetCellsFact.nil_iff.mpr holds).bindErasedJump shape tokenFresh
    flagFresh distinct evaluated bound
  exact ⟨ResetCellsFact.nil_iff.mp fact, read⟩

/-- A counted simulation at the fact `fact`, under lexical entries anchored at `root` and before
the Clight tail `clightTail`, from counted simulations at every fact `facts a` of a family, when
every state with `fact` has one of them, for every index type: the fact is only an entry premise.
-/
theorem CountedLocatedRecursiveWith.of_exists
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat} {index : Sort _}
    {fact : Runtime.State → Prop} {facts : index → Runtime.State → Prop}
    {code : Code .impure} {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (cases : ∀ source, fact source → ∃ a, facts a source)
    (recursive : ∀ a,
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom (facts a) code root
        clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom fact code root
      clightTail := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds
  obtain ⟨a, holdsAt⟩ := cases sourceState holds
  exact recursive a reservedValid rootAvoids rootBelow localsUnreserved located counts holdsAt

/-- A counted simulation at `fact` is one at `fact` and any further fact `extra`. -/
theorem CountedLocatedRecursiveWith.of_and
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    {fact extra : CertiLean.Runtime.State → Prop} {code : Code .impure}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (recursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom fact code root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom (fun state => fact state ∧ extra state) code
      root clightTail :=
  CountedLocatedRecursiveWith.of_exists (index := Unit) (facts := fun _ => fact)
    (fun _ holds => ⟨(), holds.1⟩) fun _ => recursive

namespace LocatedEntryRelation

open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge

open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The fast arm at the reuse cell inside open reuse cells.** Every fast arm
`(let u := oproj[i] x; dec u)*; jmp j x c` that `releasedFields j x c` parses has a counted
simulation at the fact `ResetArmCellsFact frame owned x cells cell fields j c code` of its code
`code`, with the reuse cells `cells` of enclosing reset blocks open, under lexical entries anchored
at `root`, when every jump `jmp j x c` has one at its fact (`jump`), for every frame, list of owned
locals, list of open cells, reuse cell and list of fields, whatever the counts of the fields:
`countedReleasedFieldsRecursive` at the cells `cell :: cells`, each projected local an object by
`ResetArmCellsFact.objectType`, each field ready for its final `dec` by
`ResetArmCellsFact.decrementReady` and its release kept by `ResetArmCellsFact.referenceDecrement`.
A field of count 1 is freed although the cell still names it.
-/
theorem countedReleasedFieldsAtCells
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
    {j x c : FVarId} {root : Option LexicalRoot}
    {headroom : Nat}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cells : List CertiLean.Runtime.Address} {cell : CertiLean.Runtime.Address}
    {fields : List CertiLean.Runtime.Value}
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (jump :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar x, .fvar c] →
        CountedLocatedRecursiveWith program runtime primitives
          Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
          functionContinuation executionContinuation targetLocals rootAllocation reserved
          rootMemory sourceJoins sourceResult resultRelation headroom
          (ResetArmCellsFact frame owned x cells cell fields j c (.jmp j args)) (.jmp j args)
          root)
    {fuel : Nat} {code : Code .impure} {released : List (FVarId × Nat)}
    (parsed : Source.Ownership.releasedFields j x c fuel code = some released) :
    CountedLocatedRecursiveWith program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom
      (ResetArmCellsFact frame owned x cells cell fields j c code) code root :=
  countedReleasedFieldsRecursive (fact := ResetArmCellsFact frame owned x cells cell fields j c)
    (cells := cell :: cells) certificate composites_eq includes decrementRefinement
    checkedProgramInput header functionNames compatibility (fun _ holds => holds.objectType)
    (fun value holds read projection =>
      ResetArmCellsFact.decrementReady value holds read projection)
    (fun value holds read projection decrement =>
      ResetArmCellsFact.referenceDecrement value holds read projection decrement)
    jump parsed

end LocatedEntryRelation

namespace JumpStructuralEnvironment

/--
**The jump of a fast arm into `del token; rest`.** Under lexical entries anchored at `root`, the
jump `jmp j x c` that ends a fast arm, to join points `j (token flag)` whose body is
`del token; rest`, has a counted simulation at the fast-arm fact `ResetArmFact frame
(kept ++ x :: owned) x cell fields j c`, at any Clight tail, for every frame, pair of lists of
owned locals, reuse cell and list of fields, when the names of `token` and `flag` differ from each
other and from the owned locals, `rest` emits no join point (`restJoins`), and `rest` has a counted
simulation at the covered fact `CoveredFact frame (kept ++ owned)` from unanchored located entries
at the Clight tail `[]`, under every continuation with the call continuation of
`executionContinuation` (`restRecursive`): binding `x` to `token` gives the fast-arm fact with no
pending field (`ResetArmFact.bindJump`), `token` names the counted constructor at `cell`
(`ResetCellFact.deleteLive`), and its deletion reaches the covered fact of the other owned locals
(`ResetCellFact.deleteObject`), at `countedDeleteJumpRecursive`.
-/
theorem countedResetArmJumpRecursive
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (deleteHeader :
      DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime projectionIds
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {j x c : FVarId}
    {arguments : Array (Arg .impure)}
    {clightTail : List Clight.Statement}
    {token flag : Param .impure}
    {rest : Code .impure}
    {frame : List CertiLean.Runtime.Value} {owned kept : List FVarId}
    {cell : CertiLean.Runtime.Address} {fields : List CertiLean.Runtime.Value}
    (body :
      ∀ {declaration : FunDecl .impure},
        sourceJoins j = some declaration → declaration.value = .del token.fvarId rest)
    (params :
      ∀ {declaration : FunDecl .impure},
        sourceJoins j = some declaration → declaration.params.toList = [token, flag])
    (tokenFresh : ∀ other ∈ kept ++ x :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ kept ++ x :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (restJoins : Direct.emitJoinPoints directContext rest = .ok [])
    (restRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
            lowered functionContinuation bodyContinuation targetLocals rootAllocation reserved
            rootMemory sourceJoins sourceResult resultRelation headroom
            (CoveredFact frame (kept ++ owned)) rest) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom
      (ResetArmFact frame (kept ++ x :: owned) x cell fields j c (.jmp j arguments))
      (.jmp j arguments) root clightTail :=
  structural.countedDeleteJumpRecursive
    (bodyFact := fun state => ResetCellFact frame (token.fvarId :: (kept ++ owned)) cell [] state ∧
      state.read token.fvarId = some (.heap cell))
    includes decrementRefinement checkedProgramInput deleteHeader functionNames
    argumentsEnvironment header body
    (fun {_} lookup {_ _ _} holds evaluated bound => by
      rw [params lookup] at bound
      exact (ResetArmFact.bindJump holds tokenFresh flagFresh distinct evaluated bound).imp_right
        And.left)
    (fun holds => holds.1.deleteLive holds.2)
    (fun holds read delete => by
      obtain rfl := Option.some.inj (holds.2.symm.trans read)
      exact holds.1.deleteObject holds.2 delete)
    restJoins restRecursive

/--
**The jump into `del token; rest` from the slow arm.** Under lexical entries anchored at `root`, a
jump `jmp j ◾ c` to join points `j (token flag)` whose body is `del token; rest` has a counted
simulation at the covered fact `CoveredFact frame owned`, at any Clight tail, for every frame and
list of owned locals, when the names of `token` and `flag` differ from each other and from the
owned locals, `rest` emits no join point (`restJoins`), and `rest` has a counted simulation at the
same covered fact from unanchored located entries at the Clight tail `[]`, under every continuation
with the call continuation of `executionContinuation` (`restRecursive`): binding the arguments
keeps the covered fact and `token` reads the erased value (`CoveredFact.bindErasedJump`), which
names no heap object, and deleting it keeps the state (`DeleteObject.tagged`), at
`countedDeleteJumpRecursive`.
-/
theorem countedResetSlowJumpRecursive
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (deleteHeader :
      DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime projectionIds
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {j c : FVarId}
    {arguments : Array (Arg .impure)}
    {clightTail : List Clight.Statement}
    {token flag : Param .impure}
    {rest : Code .impure}
    (body :
      ∀ {declaration : FunDecl .impure},
        sourceJoins j = some declaration → declaration.value = .del token.fvarId rest)
    (params :
      ∀ {declaration : FunDecl .impure},
        sourceJoins j = some declaration → declaration.params.toList = [token, flag])
    (shape : arguments.toList = [.erased, .fvar c])
    (tokenFresh : ∀ other ∈ owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (restJoins : Direct.emitJoinPoints directContext rest = .ok [])
    (restRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
            lowered functionContinuation bodyContinuation targetLocals rootAllocation reserved
            rootMemory sourceJoins sourceResult resultRelation headroom
            (CoveredFact frame owned) rest) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom (CoveredFact frame owned)
      (.jmp j arguments) root clightTail :=
  structural.countedDeleteJumpRecursive
    (bodyFact := fun state => CoveredFact frame owned state ∧
      state.read token.fvarId = some CertiLean.Runtime.Value.erased)
    includes decrementRefinement checkedProgramInput deleteHeader functionNames
    argumentsEnvironment header body
    (fun {_} lookup {_ _ _} holds evaluated bound => by
      rw [params lookup] at bound
      exact CoveredFact.bindErasedJump holds shape tokenFresh flagFresh distinct evaluated bound)
    (fun holds => by
      intro _ _ read _
      have same := Option.some.inj (holds.2.symm.trans read)
      simp [CertiLean.Runtime.Value.erased] at same)
    (fun holds read delete => by
      obtain rfl := Option.some.inj (holds.2.symm.trans read)
      change CertiLean.Runtime.DeleteObject (.tagged 0) _ _ at delete
      cases delete
      exact holds.1)
    restJoins restRecursive

end JumpStructuralEnvironment

namespace LocatedEntryRelation

/--
`countedResetSlowArmCellsWith` under one further entry premise `extra` that every increment by
`1` and every reference decrement with its release keeps (`KeepsIncrementZero`, `KeepsDecrement`,
`KeepsRelease`, `KeepsPreserveTarget`; `ScalarHeapReady` meets them all): the slow arm
`(inc z)*; dec x; jmp j ◾ c` has a simulation under `CountsReady`, the cell fact and `extra` when
the jump has one under the same three premises. The other premises are those of
`countedResetSlowArmCellsWith`.
-/
theorem countedResetSlowArmCellsExtra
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
    {headroom : Nat}
    {frame : List CertiLean.Runtime.Value} {owned masked : List FVarId}
    {cells : List CertiLean.Runtime.Address}
    {keep : CertiLean.Runtime.State → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {root : Option LexicalRoot}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {j x c : FVarId}
    (named : ∀ cell ∈ cells, CertiLean.Runtime.Value.heap cell ∈ frame)
    (maskedAway :
      ∀ {state : CertiLean.Runtime.State} {z : FVarId} {value : CertiLean.Runtime.Value},
        keep state → z ∈ masked → state.read z = some value → ∀ cell ∈ cells, value ≠ .heap cell)
    (incrementKeep :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
        keep source → (∀ cell ∈ cells, value ≠ .heap cell) →
          CertiLean.Runtime.Increment value 1 true false source later → keep later)
    (decrementKeep :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
        keep source → (∀ cell ∈ cells, later.heap cell = source.heap cell) →
          CertiLean.Runtime.ReferenceDecrement value 1 true false none source later →
            keep later)
    (extraIncrement : KeepsIncrementZero extra)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (jump :
      ∀ {args : Array (Arg .impure)} {kept : List FVarId},
        args.toList = [.erased, .fvar c] → kept.Perm (masked ++ owned) →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
            primitives projectionIds directContext lowered functionContinuation
            executionContinuation targetLocals rootAllocation sourceJoins sourceResult
            resultRelation (.jmp j args) [] root
            (entryPremises :=
              [CountsReady headroom,
                fun _ state _ => ResetCellsFact frame kept cells [] state ∧ keep state, extra]))
    {fuel : Nat} {code : Code .impure}
    (parsed : Source.Ownership.maskedFields j x c fuel code = some masked) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation code [] root
      (entryPremises :=
        [CountsReady (headroom + masked.length),
          fun _ state _ => ResetCellsFact frame (x :: owned) cells [] state ∧ keep state,
          extra]) := by
  have arms : ∀ pre : List FVarId, (pre ++ masked).Perm masked →
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult
        resultRelation code [] root
        (entryPremises :=
          [CountsReady (headroom + masked.length),
            fun _ state _ => ResetCellsFact frame (pre ++ x :: owned) cells [] state ∧ keep state,
            extra]) :=
    Source.Ownership.maskedFields_induction
      (motive := fun code pending => ∀ pre : List FVarId, (pre ++ pending).Perm masked →
        LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
          primitives projectionIds directContext lowered functionContinuation
          executionContinuation targetLocals rootAllocation sourceJoins sourceResult
          resultRelation code [] root
          (entryPremises :=
            [CountsReady (headroom + pending.length),
              fun _ state _ => ResetCellsFact frame (pre ++ x :: owned) cells [] state ∧
                keep state,
              extra]))
      (fun {z _ _} nextRecursive => by
        intro pre reorder
        have step := nextRecursive (z :: pre) (List.perm_middle.symm.trans reorder)
        have member : z ∈ masked := reorder.subset (List.mem_append_right pre List.mem_cons_self)
        simp only [List.length_cons, ← Nat.add_assoc]
        exact LocatedEntryRelation.countedIncRecursiveWith (certified := certified) includes
          checkedProgramInput incrementHeader directTarget functionNames (count := 1)
          (by decide)
          (fun holds read step fits =>
            ⟨holds.1.increment read step (maskedAway holds.2 member read)
              fun address object references _ lookup single => by
                have room := fits address object lookup
                rw [single] at room
                exact room, incrementKeep holds.2 (maskedAway holds.2 member read) step⟩)
          extraIncrement step)
      (fun shape => by
        intro pre reorder
        simp only [List.append_nil] at reorder
        simp only [List.length_nil, Nat.add_zero]
        -- The value of `x` names no open cell, so it is released as a pending value.
        have unowned :
            ∀ {source : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
              ResetCellsFact frame (pre ++ x :: owned) cells [] source →
                source.read x = some value →
                  ResetCellsFact frame (pre ++ owned) cells [value] source := by
          intro source value holds read
          have moved := holds.perm (List.perm_middle.filterMap _)
          exact moved.unown read fun cell member =>
            moved.away_frame member (named cell member) value
              (List.mem_append_right _ (List.mem_filterMap.mpr ⟨x, List.mem_cons_self, read⟩))
        exact countedDecCallRecursiveWith (certified := certified) includes
          decrementRefinement checkedProgramInput decrementHeader functionNames (closures := false)
          (cells := cells)
          (fun {_} holds {_ _} read lookup final =>
            (unowned holds.1 read).decrementReady read read lookup final)
          (fun holds read step =>
            ⟨(unowned holds.1 read).referenceDecrement step, decrementKeep holds.2
              (fun _ member => (unowned holds.1 read).heap_cell_of_referenceDecrement step member)
              step⟩)
          extraDecrement extraRelease extraPreserve (fun freed => nomatch freed)
          (jump shape (reorder.append_right owned)))
      parsed
  exact arms [] (List.Perm.refl masked)

/--
**The slow arm of the reset switch inside open reuse cells, up to its jump.** Under lexical entries
anchored at `root`, every slow arm `(inc z)*; dec x; jmp j ◾ c` that `maskedFields j x c` parses,
with the list `masked` of the variables that it increments, has a counted simulation from the
headroom `headroom + masked.length` at `ResetCellsFact frame (x :: owned) cells []` and a fact
`keep`, for every frame, pair of lists of owned locals `owned` and `masked`, list `cells` of open
reuse cells that the frame names (`named`) and fact `keep` that every increment of a value naming
no open cell (`incrementKeep`) and every reference decrement that keeps the objects at the open
cells (`decrementKeep`) keeps and under which no local of `masked` names an open cell
(`maskedAway`), when the jump has one from `headroom` at
`ResetCellsFact frame kept cells []` and `keep` for every reordering `kept` of `masked ++ owned`
(`jump`): each `inc z` adds `z` to the owned locals (`ResetCellsFact.increment` at the count `1`,
one unit of the headroom), and `dec x` releases the owned local `x`, whose value names no open cell
(`ResetCellsFact.away_frame`), as a pending value (`ResetCellsFact.unown`,
`ResetCellsFact.decrementReady`, `ResetCellsFact.referenceDecrement`).
-/
theorem countedResetSlowArmCellsWith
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
    {headroom : Nat}
    {frame : List CertiLean.Runtime.Value} {owned masked : List FVarId}
    {cells : List CertiLean.Runtime.Address}
    {keep : CertiLean.Runtime.State → Prop}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {root : Option LexicalRoot}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {j x c : FVarId}
    (named : ∀ cell ∈ cells, CertiLean.Runtime.Value.heap cell ∈ frame)
    (maskedAway :
      ∀ {state : CertiLean.Runtime.State} {z : FVarId} {value : CertiLean.Runtime.Value},
        keep state → z ∈ masked → state.read z = some value → ∀ cell ∈ cells, value ≠ .heap cell)
    (incrementKeep :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
        keep source → (∀ cell ∈ cells, value ≠ .heap cell) →
          CertiLean.Runtime.Increment value 1 true false source later → keep later)
    (decrementKeep :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
        keep source → (∀ cell ∈ cells, later.heap cell = source.heap cell) →
          CertiLean.Runtime.ReferenceDecrement value 1 true false none source later →
            keep later)
    (jump :
      ∀ {args : Array (Arg .impure)} {kept : List FVarId},
        args.toList = [.erased, .fvar c] → kept.Perm (masked ++ owned) →
          CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
            lowered functionContinuation executionContinuation targetLocals rootAllocation
            reserved rootMemory sourceJoins sourceResult resultRelation headroom
            (fun state => ResetCellsFact frame kept cells [] state ∧ keep state) (.jmp j args)
            root)
    {fuel : Nat} {code : Code .impure}
    (parsed : Source.Ownership.maskedFields j x c fuel code = some masked) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation (headroom + masked.length)
      (fun state => ResetCellsFact frame (x :: owned) cells [] state ∧ keep state) code
      root :=
  LocatedRecursiveWith.withTrue_iff.mp
    (countedResetSlowArmCellsExtra (extra := fun _ _ _ => True) includes decrementRefinement
      checkedProgramInput incrementHeader decrementHeader directTarget functionNames named
      maskedAway incrementKeep decrementKeep (by unfold KeepsIncrementZero; intros; trivial)
      (by unfold KeepsDecrement; intros; trivial) (by unfold KeepsRelease; intros; trivial)
      (by unfold KeepsPreserveTarget; intros; trivial)
      (fun arguments reorder => LocatedRecursiveWith.withTrue_iff.mpr (jump arguments reorder))
      parsed)

/--
**The slow arm of the reset switch, up to its jump.** Under lexical entries anchored at `root`,
every slow arm `(inc z)*; dec x; jmp j ◾ c` that `maskedFields j x c` parses, with the list
`masked` of the variables that it increments, has a counted simulation from the headroom
`headroom + masked.length` at `CoveredFact frame (x :: owned)` and a fact `keep`, for every frame,
pair of lists of owned locals `owned` and `masked` and fact `keep` that every increment
(`incrementKeep`) and every reference decrement (`decrementKeep`) keeps, when the jump has one
from `headroom` at `CoveredFact frame kept` and `keep` for every reordering `kept` of
`masked ++ owned` (`jump`): `countedResetSlowArmCellsWith` at no open cell, where
`ResetCellsFact` is `CoveredFact` (`ResetCellsFact.nil_iff`).
-/
theorem countedResetSlowArmWith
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
    {headroom : Nat}
    {frame : List CertiLean.Runtime.Value} {owned masked : List FVarId}
    {keep : CertiLean.Runtime.State → Prop}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {root : Option LexicalRoot}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {j x c : FVarId}
    (incrementKeep :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
        keep source → CertiLean.Runtime.Increment value 1 true false source later → keep later)
    (decrementKeep :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
        keep source → CertiLean.Runtime.ReferenceDecrement value 1 true false none source later →
          keep later)
    (jump :
      ∀ {args : Array (Arg .impure)} {kept : List FVarId},
        args.toList = [.erased, .fvar c] → kept.Perm (masked ++ owned) →
          CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
            lowered functionContinuation executionContinuation targetLocals rootAllocation
            reserved rootMemory sourceJoins sourceResult resultRelation headroom
            (fun state => CoveredFact frame kept state ∧ keep state) (.jmp j args) root)
    {fuel : Nat} {code : Code .impure}
    (parsed : Source.Ownership.maskedFields j x c fuel code = some masked) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation (headroom + masked.length)
      (fun state => CoveredFact frame (x :: owned) state ∧ keep state) code root := by
  have arm := countedResetSlowArmCellsWith (cells := []) (frame := frame) (owned := owned)
    (keep := keep) includes decrementRefinement checkedProgramInput incrementHeader
    decrementHeader directTarget functionNames (fun _ member => absurd member List.not_mem_nil)
    (fun _ _ _ _ member => absurd member List.not_mem_nil)
    (fun kept _ step => incrementKeep kept step) (fun kept _ step => decrementKeep kept step)
    (fun shape reorder => by
      intro valid avoids below unreserved _ _ _ _ _ located counts holds
      exact jump shape reorder valid avoids below unreserved located counts
        ⟨ResetCellsFact.nil_iff.mp holds.1, holds.2⟩)
    parsed
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  exact arm valid avoids below unreserved located counts
    ⟨ResetCellsFact.nil_iff.mpr holds.1, holds.2⟩

end LocatedEntryRelation

namespace JumpStructuralEnvironment

/--
**The slow arm of the reset switch, into `del token; rest`.** Under lexical entries anchored at
`root`, every slow arm `(inc z)*; dec x; jmp j ◾ c` that `maskedFields j x c` parses, with the list
`masked` of the variables that it increments, has a counted simulation from the headroom
`headroom + masked.length` at the covered fact `CoveredFact frame (x :: owned)`, for every frame and
pair of lists of owned locals `owned` and `masked`, when the join points `j (token flag)` run
`del token; rest`, the names of `token` and `flag` differ from each other and from `masked ++
owned`, `rest` emits no join point (`restJoins`), and `rest` has a counted simulation at
`CoveredFact frame (masked ++ owned)` from unanchored located entries at the Clight tail `[]`,
under every continuation with the call continuation of `executionContinuation`
(`restRecursive`): `countedResetSlowArmWith` at the fact `True`, whose jump is
`countedResetSlowJumpRecursive` at a reordering of `masked ++ owned`, from which the covered fact
of `rest` follows (`OwnedLocalsCovered.perm`, `CountedLocatedRecursiveWith.of_exists`).
-/
theorem countedResetSlowArmRecursive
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    {frame : List CertiLean.Runtime.Value} {owned masked : List FVarId}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (deleteHeader :
      DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime projectionIds
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {j x c : FVarId}
    {token flag : Param .impure}
    {rest : Code .impure}
    (body :
      ∀ {declaration : FunDecl .impure},
        sourceJoins j = some declaration → declaration.value = .del token.fvarId rest)
    (params :
      ∀ {declaration : FunDecl .impure},
        sourceJoins j = some declaration → declaration.params.toList = [token, flag])
    (tokenFresh : ∀ other ∈ masked ++ owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ masked ++ owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (restJoins : Direct.emitJoinPoints directContext rest = .ok [])
    (restRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
            lowered functionContinuation bodyContinuation targetLocals rootAllocation reserved
            rootMemory sourceJoins sourceResult resultRelation headroom
            (CoveredFact frame (masked ++ owned)) rest)
    {fuel : Nat} {code : Code .impure}
    (parsed : Source.Ownership.maskedFields j x c fuel code = some masked) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation (headroom + masked.length)
      (CoveredFact frame (x :: owned)) code root :=
  CountedLocatedRecursiveWith.of_exists
    (facts := fun (_ : Unit) state => CoveredFact frame (x :: owned) state ∧ True)
    (fun _ holds => ⟨(), holds, trivial⟩)
    (fun _ => LocatedEntryRelation.countedResetSlowArmWith (keep := fun _ => True) includes
      decrementRefinement checkedProgramInput incrementHeader decrementHeader directTarget
      functionNames (fun _ _ => trivial) (fun _ _ => trivial)
      (fun {_ kept} shape reorder => CountedLocatedRecursiveWith.of_and
        (fact := CoveredFact frame kept)
        (structural.countedResetSlowJumpRecursive includes decrementRefinement
          checkedProgramInput deleteHeader functionNames argumentsEnvironment header body params
          shape (fun other member => tokenFresh other (reorder.mem_iff.mp member))
          (fun other member => flagFresh other (reorder.mem_iff.mp member)) distinct restJoins
          (fun same => CountedLocatedRecursiveWith.of_exists
            (facts := fun (_ : Unit) => CoveredFact frame (masked ++ owned))
            (fun _ holds => ⟨(), holds.1.perm reorder, holds.2.1, holds.2.2⟩)
            (fun _ => restRecursive same))))
      parsed)

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The fast arm of the reset switch, from `isShared` to `del token; rest`.** Under lexical entries
anchored at `root`, every fast arm `(let u := oproj[i] x; dec u)*; jmp j x c` that
`releasedFields j x c` parses has a counted simulation at `keptFact ∧ ExclusiveLive x`, the fact
that `countedResetSwitchRecursive` hands to the fast arm, for every fact `keptFact`, frame and
pair of lists of owned locals, when every state with that fact has the fast-arm fact
`ResetArmFact frame (kept ++ x :: owned) x cell fields j c` of the arm at some cell and list of
fields (`entry`, e.g. `ResetArmFact.of_exclusiveLive`), and the join points `j (token flag)` run
`del token; rest` with the premises of `countedResetArmJumpRecursive`: the arm at each cell
(`LocatedEntryRelation.countedReleasedFieldsAtCells` at no open cell) ends with the jump at that
cell (`countedResetArmJumpRecursive`), and the cell is only an entry premise
(`CountedLocatedRecursiveWith.of_exists`).
-/
theorem countedResetFastArmRecursive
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
    {headroom : Nat}
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (deleteHeader :
      DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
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
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {j x c : FVarId}
    {token flag : Param .impure}
    {rest : Code .impure}
    {frame : List CertiLean.Runtime.Value} {owned kept : List FVarId}
    {keptFact : Runtime.State → Prop}
    (body :
      ∀ {declaration : FunDecl .impure},
        sourceJoins j = some declaration → declaration.value = .del token.fvarId rest)
    (params :
      ∀ {declaration : FunDecl .impure},
        sourceJoins j = some declaration → declaration.params.toList = [token, flag])
    (tokenFresh : ∀ other ∈ kept ++ x :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ kept ++ x :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (restJoins : Direct.emitJoinPoints directContext rest = .ok [])
    (restRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          CountedLocatedRecursiveWith program runtime primitives
            Program.GeneratedMainInlineHeader.identifiers.projection directContext
            lowered functionContinuation bodyContinuation targetLocals rootAllocation reserved
            rootMemory sourceJoins sourceResult resultRelation headroom
            (CoveredFact frame (kept ++ owned)) rest)
    {fuel : Nat} {code : Code .impure} {released : List (FVarId × Nat)}
    (parsed : Source.Ownership.releasedFields j x c fuel code = some released)
    (entry :
      ∀ {source : Runtime.State}, keptFact source → CertiLean.Runtime.ExclusiveLive x source →
        ∃ cell fields, ResetArmFact frame (kept ++ x :: owned) x cell fields j c code source) :
    CountedLocatedRecursiveWith program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom
      (fun source => keptFact source ∧ CertiLean.Runtime.ExclusiveLive x source) code root :=
  CountedLocatedRecursiveWith.of_exists
    (facts := fun (pair : CertiLean.Runtime.Address × List CertiLean.Runtime.Value) =>
      ResetArmFact frame (kept ++ x :: owned) x pair.1 pair.2 j c code)
    (fun _ holds => by
      obtain ⟨cell, fields, arm⟩ := entry holds.1 holds.2
      exact ⟨(cell, fields), arm⟩)
    (fun _ =>
      LocatedEntryRelation.countedReleasedFieldsAtCells (cells := []) certificate composites_eq
        includes decrementRefinement checkedProgramInput decrementHeader functionNames compatibility
        (fun _ => structural.countedResetArmJumpRecursive includes decrementRefinement
          checkedProgramInput deleteHeader functionNames argumentsEnvironment header body params
          tokenFresh flagFresh distinct restJoins restRecursive)
        parsed)

end JumpStructuralEnvironment

end CertiLean.CompCert.V318.Concrete.Runtime

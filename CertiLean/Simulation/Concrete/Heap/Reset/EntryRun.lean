/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Covered.ResetEntry
public import CertiLean.Source.Ownership.ResetSwitchRun
public import CertiLean.Source.Ownership.ReuseArms

import all Lean.Compiler.LCNF.Basic

/-!
# The source run of a covered reset block up to the body of its join point

A covered reset block `jp resetjp t f := body; next`, whose continuation `next` is the `isShared`
switch on an owned local `x` that `Source.Ownership.resetSwitchOf?` reads, runs in the source
model alone (no target state) from its entry fact to the body of `resetjp` at the entry fact of
that body, `ResetReuseEntryHeldCells`, with the counts' room for the increments of the slow arm
spent. These are the source halves of the simulations
`JumpStructuralEnvironment.countedCoveredResetEntryCellsErasedExtra`, for every program and every
primitive set whose decrements refine the concrete ones (`DecrementRefinement`).

* `resetEntryRunCells`: inside open reuse cells `cells` that the frame names, from
  `ResetCellsFact` of `x` and the owned locals, the field positions of the reset
  (`ResetPositions`), the boxed owned locals and room for `headroom + masked.length`, every run of
  the block continues with a run of `body` from a state of `ResetReuseEntryHeldCells` with these
  locals boxed and room for `headroom`, in which `t` reads the erased value whenever `f` reads `1`.
* `resetEntryRun`: its case at no open cell, from the covered fact of `x` and the owned locals,
  to `ResetReuseEntry`.
* `resetLetsRunCells`, `resetLetsRun`: the `let`s of `ResetLets` at the start of the body keep
  `ResetReuseEntryHeldCells`, the boxed owned locals and the room of the counts.
* `storedFieldsRun`, `storedScalarsRun`, `reuseJumpRun`, `reuseJoinRun`: every run of a reuse
  block `jp reusejp z := body; cases f ...` whose `cases` `Source.Ownership.reuseSwitchOf?` reads
  is a run of `body` from a state of the body's fact, for every choice of the arm facts.
* `reuseHeldRun`: `reuseJoinRun` at the facts of a reuse switch on the owned locals `held` of
  `ResetReuseEntryHeld`, to the covered fact of `z` and the remaining owned locals.
* `resetReuseRun`: the three together for the `resetReuse` case of `CoveredJoinsReadyWith`: every
  run of the reset block from its entry fact with room for `headroom + masked.length` is a run of
  the reuse body from the covered fact of `z` and the remaining owned locals with room for
  `headroom`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.EmitC

/-- Binding two values to two parameters writes the first parameter, then the second. -/
private theorem bindParams_pair {primitives : Runtime.Primitives} {token flag : Param .impure}
    {first second : CertiLean.Runtime.Value} {state bound : CertiLean.Runtime.State}
    (binding :
      bindParams (Runtime.model primitives) [token, flag] [first, second] state = some bound) :
    bound = (state.write token.fvarId first).write flag.fvarId second :=
  (Option.some.inj binding).symm

/-- **The source run of a covered reset block inside open reuse cells, up to the body of its join
point.** For every program, primitive set whose decrements refine the concrete ones, join
environment, frame, list of owned locals, list of field indices, list of open reuse cells that the
frame names (`named`) and headroom: every run of `jp resetjp t f := body; next`, whose continuation
`next` is the `isShared` switch on `x` (`switch`) with typed fast arms (`typed`) and fresh names as
in `countedCoveredResetEntryCellsErasedExtra`, from a state of `ResetCellsFact` of `x` and the
owned locals at `cells`, the field positions of the reset (`positions`), the boxed owned locals and
the masked locals (`boxed`) and room for `headroom + masked.length` (`fits`), continues with a run
of `body` to the same outcome from a state of `ResetReuseEntryHeldCells` at the owned locals
`masked ++ owned`, with these locals boxed and room for `headroom`, in which `t` reads the erased
value whenever `f` reads `1`. The fast arm keeps `ResetArmCellsFact`
(`ResetArmCellsFact.ofCellsFact`, `.referenceDecrement`, `.bindJump`); the slow arm spends one
unit of room per masked local (`ResetCellsFact.increment`), then releases `x` as a pending value
(`ResetCellsFact.unown`, `.referenceDecrement`) and binds the erased token
(`ResetCellsFact.bindErasedJump`); the boxed locals stay boxed, as every write is of a fresh name
(`ObjectLocalsBoxed.write_fresh`); the run of the switch is `Exec.resetSwitchWith`. -/
theorem resetEntryRunCells {primitives : Runtime.Primitives}
    (refinement : CertiLean.Runtime.DecrementRefinement primitives)
    {directContext : Direct.Context} {joins : JoinEnv} {fuel : Nat}
    {decl : FunDecl .impure} {next : Code .impure} {sw : Source.Ownership.ResetSwitch}
    {token flag : Param .impure} {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {indices : List Nat} {cells : List CertiLean.Runtime.Address} {headroom : Nat}
    {state : CertiLean.Runtime.State} {outcome : ExecResult (Runtime.model primitives)}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (params : decl.params.toList = [token, flag])
    (typed : Source.Ownership.resetArmsTyped next = true)
    (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
    (checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name)
    (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
    (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (named : ∀ cell ∈ cells, CertiLean.Runtime.Value.heap cell ∈ frame)
    (covered : ResetCellsFact frame (sw.origin :: owned) cells [] state)
    (positions : ResetPositions sw.origin sw.released sw.masked indices state)
    (boxed : ObjectLocalsBoxed directContext (sw.masked ++ owned) state)
    (fits : CountsFit (headroom + sw.masked.length) state)
    (execution : Exec (Runtime.model primitives) joins state (.jp decl next) outcome) :
    ∃ atEntry : CertiLean.Runtime.State,
      ResetReuseEntryHeldCells directContext frame (sw.masked ++ owned) sw.masked indices sw.size
        token.fvarId flag.fvarId cells atEntry ∧
      ObjectLocalsBoxed directContext (sw.masked ++ owned) atEntry ∧
      (atEntry.read flag.fvarId = some (.scalar (.uint8 1)) →
        atEntry.read token.fvarId = some CertiLean.Runtime.Value.erased) ∧
      CountsFit headroom atEntry ∧
      Exec (Runtime.model primitives) (joins.insert decl) atEntry decl.value outcome := by
  replace execution := (Exec.joinPoint_iff _ _ _ _ _ _).mp execution
  obtain ⟨_, _, letDecl, cases, fastCode, _, -, hnext, -, -, -, hne, hfast, -, hreleased, -, -,
    -⟩ := Source.Ownership.resetSwitchOf?_eq_some switch
  have originCheck : sw.origin.name ≠ sw.check.name := fun same =>
    hne (congrArg FVarId.mk same).symm
  have maskedCheck : ∀ other ∈ sw.masked, other.name ≠ sw.check.name := fun other member =>
    checkFresh other (List.mem_append_left _ member)
  have ownedCheck : ∀ other ∈ sw.origin :: owned, other.name ≠ sw.check.name := by
    intro other member
    rcases List.mem_cons.mp member with rfl | member
    · exact originCheck
    · exact checkFresh other (List.mem_append_right _ member)
  have slowMember :
      ∀ {other : FVarId}, other ∈ sw.masked ++ owned → other ∈ sw.masked ++ sw.origin :: owned := by
    intro other member
    rcases List.mem_append.mp member with masked | rest
    · exact List.mem_append_left _ masked
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ rest)
  obtain ⟨cell, object, fields, usizeFields, scalarBytes, read, lookup, payload, maskedReads,
    spread⟩ := id positions
  have outside : cell ∉ cells := fun inside =>
    covered.away_frame inside (named cell inside) (.heap cell)
      (List.mem_append_right _ (List.mem_filterMap.mpr ⟨sw.origin, List.mem_cons_self, read⟩)) rfl
  have nonScalar : ∀ value ∈ fields, ∀ scalar, value ≠ .scalar scalar := by
    obtain ⟨children, childrenEq, present⟩ := covered.present cell object outside lookup
    have mine : object.payload.synchronousChildren? = some fields := by
      rw [payload]
      rfl
    have sameChildren : children = fields := Option.some.inj (childrenEq.symm.trans mine)
    subst sameChildren
    intro value member scalar same
    subst same
    exact present _ member
  have length : fields.length = sw.size := by
    have masks := congrArg List.length maskedReads
    have total := spread.length_eq
    simp only [List.length_map, List.length_append, List.length_range] at masks total
    show fields.length = sw.masked.length + sw.released.length
    omega
  -- No local of `masked` reads an open cell: it reads a field of the cell of `x`.
  have maskedAway : ∀ z ∈ sw.masked, ∀ value, state.read z = some value → ∀ other ∈ cells,
      value ≠ .heap other := by
    intro z member value zRead other inside
    have found : some value ∈ indices.map (fun index => fields[index]?) := by
      rw [← maskedReads]
      exact List.mem_map.mpr ⟨z, member, zRead⟩
    obtain ⟨index, -, field⟩ := List.mem_map.mp found
    exact covered.child_ne_cell inside outside lookup (by rw [payload]; rfl) value
      (List.mem_of_getElem? field)
  obtain ⟨atJump, atEntry, arm, run⟩ := CertiLean.Exec.resetSwitchWith refinement
    (fast := fun pairs current => ∃ armFuel code,
      Source.Ownership.releasedFields decl.fvarId sw.origin sw.check armFuel code = some pairs ∧
      ResetArmCellsFact frame (sw.masked ++ sw.origin :: owned) sw.origin cells cell fields
        decl.fvarId sw.check code current ∧
      current.read sw.check = some (.scalar (.uint8 0)) ∧
      sw.masked.map current.read = indices.map (fun index => fields[index]?) ∧
      (∀ pair ∈ pairs, pair.1.name ≠ sw.check.name) ∧
      ObjectLocalsBoxed directContext (sw.masked ++ owned) current ∧
      CountsFit (headroom + sw.masked.length) current)
    (slow := fun zs current => ∃ pre : List FVarId, (pre ++ zs).Perm sw.masked ∧
      ResetCellsFact frame (pre ++ sw.origin :: owned) cells [] current ∧
      current.read sw.check = some (.scalar (.uint8 1)) ∧
      ObjectLocalsBoxed directContext (sw.masked ++ owned) current ∧
      (∀ z ∈ sw.masked, ∀ value, current.read z = some value → ∀ other ∈ cells,
        value ≠ .heap other) ∧
      CountsFit (headroom + zs.length) current)
    (slowDone := fun current => ResetCellsFact frame (sw.masked ++ owned) cells [] current ∧
      current.read sw.check = some (.scalar (.uint8 1)) ∧
      ObjectLocalsBoxed directContext (sw.masked ++ owned) current ∧
      CountsFit headroom current)
    switch execution read lookup
    (fun exclusive => by
      -- The fast arm starts at `ResetArmCellsFact` of the cell of `x`, after the write of `c`.
      have written := covered.write (value := .scalar (.uint8 0)) ownedCheck
      have positions' := positions.write (value := .scalar (.uint8 0)) originCheck maskedCheck
      obtain ⟨cell', object', fields', usizeFields', scalarBytes', read', lookup', payload',
        split⟩ := ResetSplit.of_positions positions'
      have readWritten :
          (state.write sw.check (.scalar (.uint8 0))).read sw.origin = some (.heap cell) := by
        rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ originCheck]
        exact read
      obtain rfl : cell' = cell :=
        CertiLean.Runtime.Value.heap.inj (Option.some.inj (read'.symm.trans readWritten))
      obtain rfl : object' = object := Option.some.inj (lookup'.symm.trans lookup)
      have samePayload := payload'.symm.trans payload
      injection samePayload with sameFields
      subst sameFields
      refine ⟨fuel, fastCode, hreleased,
        ResetArmCellsFact.ofCellsFact written readWritten lookup
          (CertiLean.Runtime.RefCount.eq_of_isExclusive exclusive) payload hreleased
          (Source.Ownership.IsAlternative.typed ⟨letDecl, cases, hnext, selectAlt?_mem hfast⟩
            typed) releasedFresh split outside, ?_, ?_, checkReleased, boxed.write_fresh checkFresh,
        fits.write _ _⟩
      · rw [CertiLean.Runtime.State.read_write]
        simp
      · rw [← maskedReads]
        exact List.map_congr_left fun other member =>
          CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ (maskedCheck other member))
    (fun {pair pairs current later value field} holds originRead projection decrement => by
      -- One released field: its read and its decrement.
      obtain ⟨armFuel, code, parsed, armFact, checkRead, masks, checkNames, boxedNow, counts⟩ :=
        holds
      cases armFuel with
      | zero => simp [Source.Ownership.releasedFields] at parsed
      | succ armFuel =>
        rcases Source.Ownership.releasedFields_succ_eq_some parsed with
          ⟨declaration, index, rest, pairs', rfl, hvalue, hrest, same⟩ | ⟨_, -, -, same⟩
        · obtain ⟨rfl, rfl⟩ := List.cons.inj same
          have nextArm :=
            ResetArmCellsFact.referenceDecrement hvalue armFact originRead projection decrement
          obtain ⟨_, _, armParsed, -, -, -, armFresh, -⟩ := armFact
          obtain ⟨_, _, _, rfl⟩ := Source.Ownership.releasedFields_pair hvalue armParsed
          have projectedFresh := (armFresh _ List.mem_cons_self).2
          have keepRead : ∀ id : FVarId, id.name ≠ declaration.fvarId.name →
              later.read id = current.read id := fun id ne => by
            rw [decrement.preserves_read,
              CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ ne]
          refine ⟨armFuel, rest, hrest, nextArm, ?_, ?_,
            fun other member => checkNames other (List.mem_cons_of_mem _ member),
            (boxedNow.write_fresh fun other member =>
              projectedFresh other (slowMember member)).of_read fun id =>
                decrement.preserves_read id,
            (counts.write _ _).decrement decrement⟩
          · rw [keepRead _ fun equal => checkNames _ List.mem_cons_self equal.symm]
            exact checkRead
          · rw [← masks]
            exact List.map_congr_left fun other member =>
              keepRead other (projectedFresh other (List.mem_append_left _ member))
        · cases same)
    (fun _ => by
      -- The slow arm starts with no masked local incremented, after the write of `c`.
      refine ⟨[], List.Perm.refl _, covered.write ownedCheck, ?_, boxed.write_fresh checkFresh,
        fun z member value zRead other inside => maskedAway z member value ?_ other inside,
        fits.write _ _⟩
      · rw [CertiLean.Runtime.State.read_write]
        simp
      · rwa [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ (maskedCheck z member)]
          at zRead)
    (fun {z zs current later value} holds zRead step => by
      -- One increment of a masked local spends one unit of room.
      obtain ⟨pre, reorder, cellsFact, checkRead, boxedNow, away, counts⟩ := holds
      have member : z ∈ sw.masked :=
        reorder.subset (List.mem_append_right pre List.mem_cons_self)
      have sameRead := CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ step
      have room : CountsFit (headroom + zs.length + 1) current := by
        simpa [Nat.add_assoc] using counts
      refine ⟨z :: pre, List.perm_middle.symm.trans reorder,
        cellsFact.increment zRead step (away z member value zRead) ?_,
        (sameRead _).trans checkRead, boxedNow.of_read sameRead,
        fun other found otherValue otherRead =>
          away other found otherValue ((sameRead other).symm.trans otherRead),
        room.increment step⟩
      intro address object references _ found single
      have fitsAt := room address object found
      rw [single] at fitsAt
      change references + (headroom + zs.length + 1) < 2 ^ 31 at fitsAt
      omega)
    (fun {current later value} holds originRead step => by
      -- The decrement of `x` releases it as a pending value.
      obtain ⟨pre, reorder, cellsFact, checkRead, boxedNow, -, counts⟩ := holds
      simp only [List.append_nil] at reorder
      have moved := cellsFact.perm (List.perm_middle.filterMap _)
      have unowned := moved.unown originRead fun other inside =>
        moved.away_frame inside (named other inside) value
          (List.mem_append_right _
            (List.mem_filterMap.mpr ⟨sw.origin, List.mem_cons_self, originRead⟩))
      have sameRead : ∀ id, later.read id = current.read id := fun id => step.preserves_read id
      have released := unowned.referenceDecrement step
      refine ⟨released.perm ((reorder.append_right owned).filterMap _),
        (sameRead _).trans checkRead, boxedNow.of_read sameRead, ?_⟩
      simpa using counts.decrement step)
  refine ⟨atEntry, ?_⟩
  rw [params] at arm
  -- The jump writes `t` and `f`, which no owned or masked local names.
  have boxedJump : ∀ {current : CertiLean.Runtime.State} {first second},
      ObjectLocalsBoxed directContext (sw.masked ++ owned) current →
      ObjectLocalsBoxed directContext (sw.masked ++ owned)
        ((current.write token.fvarId first).write flag.fvarId second) := fun boxedNow =>
    (boxedNow.write_fresh fun other member => tokenFresh other (slowMember member)).write_fresh
      fun other member => flagFresh other (slowMember member)
  rcases arm with ⟨-, tokenValue, flagValue, ⟨armFuel, code, parsed, armFact, checkRead, masks,
      -, boxedNow, counts⟩, originRead, flagRead, bound⟩ |
    ⟨-, flagValue, ⟨cellsFact, checkRead, boxedNow, counts⟩, flagRead, bound⟩
  · -- The fast jump binds the cell of `x` and the answer `0`.
    cases armFuel with
    | zero => simp [Source.Ownership.releasedFields] at parsed
    | succ armFuel =>
      rcases Source.Ownership.releasedFields_succ_eq_some parsed with
        ⟨_, _, _, _, -, -, -, same⟩ | ⟨args, rfl, shape, -⟩
      · cases same
      · obtain rfl := Option.some.inj (flagRead.symm.trans checkRead)
        have evaluated : EvalArgs (Runtime.model primitives) atJump args.toList
            [tokenValue, .scalar (.uint8 0)] := by
          rw [shape]
          exact .cons (.fvar originRead) (.cons (.fvar checkRead) .nil)
        obtain ⟨cellFact, tokenRead, constructed⟩ :=
          ResetArmCellsFact.bindJump armFact tokenFresh flagFresh distinct evaluated bound
        obtain rfl := bindParams_pair bound
        have flagAt : ((atJump.write token.fvarId tokenValue).write flag.fvarId
            (.scalar (.uint8 0))).read flag.fvarId = some (.scalar (.uint8 0)) := by
          rw [CertiLean.Runtime.State.read_write]
          simp
        refine ⟨Or.inl ⟨cell, fields, flagAt, cellFact, tokenRead, constructed, ?_, nonScalar,
          length⟩, boxedJump boxedNow, fun one => absurd (flagAt.symm.trans one) (by decide),
          ((counts.mono (Nat.le_add_right _ _)).write _ _).write _ _, run⟩
        rw [← masks]
        exact List.map_congr_left fun other member => by
          rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _
              (flagFresh other (List.mem_append_left _ member)),
            CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _
              (tokenFresh other (List.mem_append_left _ member))]
  · -- The slow jump binds the erased value and the answer `1`.
    obtain rfl := Option.some.inj (flagRead.symm.trans checkRead)
    have evaluated : EvalArgs (Runtime.model primitives) atJump
        (#[.erased, .fvar sw.check] : Array (Arg .impure)).toList
        [.erased, .scalar (.uint8 1)] :=
      .cons .erased (.cons (.fvar checkRead) .nil)
    have erasedJump := ResetCellsFact.bindErasedJump cellsFact rfl
      (fun other member => tokenFresh other (slowMember member))
      (fun other member => flagFresh other (slowMember member)) distinct evaluated bound
    obtain rfl := bindParams_pair bound
    have flagAt : ((atJump.write token.fvarId CertiLean.Runtime.Value.erased).write
        flag.fvarId (.scalar (.uint8 1))).read flag.fvarId = some (.scalar (.uint8 1)) := by
      rw [CertiLean.Runtime.State.read_write]
      simp
    exact ⟨Or.inr ⟨flagAt, erasedJump.1, boxedJump boxedNow⟩, boxedJump boxedNow,
      fun _ => erasedJump.2, (counts.write _ _).write _ _, run⟩

/-- **The source run of a covered reset block up to the body of its join point.**
`resetEntryRunCells` at no open reuse cell: from the covered fact of `x` and the owned locals
(`ResetCellsFact.nil_iff`), the field positions and the boxed owned and masked locals, the entry
fact of the reset constructor of the covered routes, every run of the block continues with a run of
its body from a state of `ResetReuseEntry` with the owned and masked locals boxed and room for
`headroom`, for every program. -/
theorem resetEntryRun {primitives : Runtime.Primitives}
    (refinement : CertiLean.Runtime.DecrementRefinement primitives)
    {directContext : Direct.Context} {joins : JoinEnv} {fuel : Nat}
    {decl : FunDecl .impure} {next : Code .impure} {sw : Source.Ownership.ResetSwitch}
    {token flag : Param .impure} {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {indices : List Nat} {headroom : Nat}
    {state : CertiLean.Runtime.State} {outcome : ExecResult (Runtime.model primitives)}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (params : decl.params.toList = [token, flag])
    (typed : Source.Ownership.resetArmsTyped next = true)
    (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
    (checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name)
    (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
    (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (holds : CoveredFact frame (sw.origin :: owned) state ∧
      ResetPositions sw.origin sw.released sw.masked indices state ∧
      ObjectLocalsBoxed directContext (sw.masked ++ owned) state)
    (fits : CountsFit (headroom + sw.masked.length) state)
    (execution : Exec (Runtime.model primitives) joins state (.jp decl next) outcome) :
    ∃ atEntry : CertiLean.Runtime.State,
      ResetReuseEntry directContext frame owned sw.masked indices sw.size token.fvarId
        flag.fvarId atEntry ∧
      ObjectLocalsBoxed directContext (sw.masked ++ owned) atEntry ∧
      (atEntry.read flag.fvarId = some (.scalar (.uint8 1)) →
        atEntry.read token.fvarId = some CertiLean.Runtime.Value.erased) ∧
      CountsFit headroom atEntry ∧
      Exec (Runtime.model primitives) (joins.insert decl) atEntry decl.value outcome :=
  resetEntryRunCells refinement switch params typed releasedFresh checkReleased checkFresh
    tokenFresh flagFresh distinct (fun _ member => nomatch member)
    (ResetCellsFact.nil_iff.mpr holds.1) holds.2.1 holds.2.2 fits execution

/-- **A constructor `let` among the boxed owned locals of a reset block's body at open cells.**
`ResetReuseEntryHeldCells.constructorLet` from a state whose owned locals `held` hold no unboxed
scalar at an object type (`heldBoxed`) instead of a typed state, which also keeps the owned locals
boxed, for every frame, lists of locals, list of cells, state and evaluation: on the fast arm the
token reads the reuse cell, so `token :: held` are boxed as well; the new local reads the new
object (`ObjectLocalsBoxed.write`). -/
theorem ResetReuseEntryHeldCells.constructorLetBoxed {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {frame : List CertiLean.Runtime.Value}
    {held kept masked masked' consumed : List FVarId} {indices indices' : List Nat}
    {size : Nat} {token flag : FVarId} {cells : List CertiLean.Runtime.Address}
    {declaration : LetDecl .impure} {info : CtorInfo} {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (arguments_eq : arguments.toList = consumed.map fun id => (.fvar id : Arg .impure))
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (objectTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (reorder : held.Perm (consumed ++ kept))
    (keptMasked : ∀ pair ∈ masked'.zip indices', pair ∈ masked.zip indices)
    (lengths : masked.length = indices.length → masked'.length = indices'.length)
    (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
    (maskedFresh : ∀ other ∈ masked', other.name ≠ declaration.fvarId.name)
    (tokenFresh : token.name ≠ declaration.fvarId.name)
    (flagFresh : flag.name ≠ declaration.fvarId.name)
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (entry : ResetReuseEntryHeldCells directContext frame held masked indices size token flag
      cells state)
    (heldBoxed : ObjectLocalsBoxed directContext held state)
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    ResetReuseEntryHeldCells directContext frame (declaration.fvarId :: kept) masked' indices'
        size token flag cells
        ((Runtime.model primitives).write evaluatedState declaration.fvarId value) ∧
      ObjectLocalsBoxed directContext (declaration.fvarId :: kept)
        ((Runtime.model primitives).write evaluatedState declaration.fvarId value) := by
  have allocated : evaluatedState =
      (state.allocateConstructor info (consumed.filterMap state.read)).1 ∧
        value = .heap state.next := by
    have shaped := evaluation
    rw [valueShape] at shaped
    obtain ⟨values, argumentsEvaluation, rfl, rfl⟩ :=
      EvalLet.referenceConstructor_eq reference shaped
    rw [arguments_eq] at argumentsEvaluation
    obtain rfl := argumentsEvaluation.filterMap_read
    exact ⟨rfl, rfl⟩
  obtain ⟨stateEq, valueEq⟩ := allocated
  subst stateEq
  subst valueEq
  have reads : ∀ id : FVarId, id.name ≠ declaration.fvarId.name →
      ((Runtime.model primitives).write
        (state.allocateConstructor info (consumed.filterMap state.read)).1 declaration.fvarId
          (.heap state.next)).read id = state.read id := fun id ne =>
    (CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ ne).trans
      (CertiLean.Runtime.State.read_allocateConstructor _ _ _ _)
  have boxedAfter : ObjectLocalsBoxed directContext (declaration.fvarId :: kept)
      ((Runtime.model primitives).write
        (state.allocateConstructor info (consumed.filterMap state.read)).1 declaration.fvarId
          (.heap state.next)) := by
    have moved : ObjectLocalsBoxed directContext held
        (state.allocateConstructor info (consumed.filterMap state.read)).1 :=
      heldBoxed.of_read fun id => CertiLean.Runtime.State.read_allocateConstructor _ _ _ _
    have written := moved.write (localId := declaration.fvarId) (value := .heap state.next)
      fun same _ => by cases same
    refine written.subset fun id member => ?_
    rcases List.mem_cons.mp member with same | inKept
    · exact List.mem_cons.mpr (Or.inl same)
    · exact List.mem_cons_of_mem _ (reorder.symm.subset (List.mem_append_right _ inKept))
  refine ⟨?_, boxedAfter⟩
  rcases entry with ⟨cell, fields, flagRead, holds, tokenRead,
      ⟨object, usizeFields, scalarBytes, lookup, payload⟩, maskedReads, nonScalar, length⟩ |
    ⟨flagRead, covered, -⟩
  · left
    have cellNe : cell ≠ state.next := Nat.ne_of_lt (holds.below _ _ lookup)
    have tokenBoxed : ObjectLocalsBoxed directContext (token :: held) state := by
      intro id scalar type member read found
      rcases List.mem_cons.mp member with rfl | member
      · rw [tokenRead] at read
        cases read
      · exact heldBoxed member read found
    have cellFact := ResetCellsFact.constructorLet valueShape arguments_eq reference objectTypes
      ((reorder.cons token).trans List.perm_middle.symm)
      (fun other member => by
        rcases List.mem_cons.mp member with rfl | member
        · exact tokenFresh
        · exact fresh other member)
      holds
      (fun other member => by
        rcases List.mem_cons.mp member with rfl | member
        · exact List.mem_append_left _
            (List.mem_filterMap.mpr ⟨token, List.mem_cons.mpr (Or.inl rfl), tokenRead⟩)
        · exact List.mem_append_right _ (named other member))
      tokenBoxed evaluation
    have moved : (declaration.fvarId :: token :: kept).Perm (token :: declaration.fvarId :: kept) :=
      List.Perm.swap token declaration.fvarId _
    refine ⟨cell, fields, (reads flag flagFresh).trans flagRead, cellFact.perm (moved.filterMap _),
      (reads token tokenFresh).trans tokenRead,
      ⟨object, usizeFields, scalarBytes,
        (CertiLean.Runtime.State.allocate_preserves_lookup state _ cell cellNe).trans lookup,
        payload⟩, ?_, nonScalar, length⟩
    have zipped : ∀ {γ : Type} {f : FVarId → γ} {g : Nat → γ}, masked.map f = indices.map g →
        ∀ (later : List FVarId) (positions : List Nat), later.length = positions.length →
          (∀ pair ∈ later.zip positions, pair ∈ masked.zip indices) →
            later.map f = positions.map g := by
      intro γ f g same later
      induction later with
      | nil =>
          intro positions lengthEq _
          cases positions with
          | nil => rfl
          | cons _ _ => simp at lengthEq
      | cons first rest ih =>
          intro positions lengthEq sub
          cases positions with
          | nil => simp at lengthEq
          | cons position others =>
              rw [List.map_cons, List.map_cons,
                map_eq_of_mem_zip same (first, position) (sub (first, position) (by simp)),
                ih others (by simpa using lengthEq) fun pair member =>
                  sub pair (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ member)]
    exact (List.map_congr_left fun other member => reads other (maskedFresh other member)).trans
      (zipped maskedReads masked' indices'
        (lengths (by simpa only [List.length_map] using congrArg List.length maskedReads))
        keptMasked)
  · exact Or.inr ⟨(reads flag flagFresh).trans flagRead,
      ResetCellsFact.constructorLet valueShape arguments_eq reference objectTypes reorder fresh
        covered (fun other member => List.mem_append_right _ (named other member)) heldBoxed
        evaluation,
      boxedAfter⟩

/-- **The source run of the `let`s at the entry of a reset block's body.** For every program,
frame, token, flag, size of the reuse cell, list of open reuse cells that the frame names
(`named`), join environment and continuation `inner`: every run of the `let`s `lets` of `ResetLets
directContext token flag lets masked indices owned masked' indices' owned'` followed by `inner`,
from a state of `ResetReuseEntryHeldCells` at the owned locals `masked ++ owned`, with these locals
boxed and room for `headroom`, continues with a run of `inner` to the same outcome from a state of
`ResetReuseEntryHeldCells` at `masked' ++ owned'`, with these locals boxed and room for `headroom`,
when the count `1` of each new object has room for increments by `headroom` (`room`) and the
literal step is the concrete one where a `let` binds a literal (`literals`). Each constructor `let`
is `ResetReuseEntryHeldCells.constructorLetBoxed` with `CountsFit.allocateConstructor`; each
literal `let` is `ResetReuseEntryHeldCells.naturalLet`, each scalar literal `let` and each boxed
scalar `let` is `ResetReuseEntryHeldCells.writeOwned`, as their values are no references
(`scalarLiteralLet_unheaped`, `BoxedScalarValue.evalLet_result`). -/
theorem resetLetsRunCells {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary} {directContext : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {token flag : FVarId} {size headroom : Nat}
    {cells : List CertiLean.Runtime.Address} {joins : JoinEnv} {inner : Code .impure}
    {outcome : ExecResult (Runtime.model primitives)} {lets : List (LetDecl .impure)}
    {masked owned masked' owned' : List FVarId} {indices indices' : List Nat}
    (named : ∀ cell ∈ cells, CertiLean.Runtime.Value.heap cell ∈ frame)
    (room : 1 + headroom < 2 ^ 31)
    (chain : ResetLets directContext token flag lets masked indices owned masked' indices' owned')
    (literals : ResetLiterals primitives runtimeHeader lets)
    {state : CertiLean.Runtime.State}
    (holds : ResetReuseEntryHeldCells directContext frame (masked ++ owned) masked indices size
      token flag cells state)
    (boxed : ObjectLocalsBoxed directContext (masked ++ owned) state)
    (fits : CountsFit headroom state)
    (execution :
      Exec (Runtime.model primitives) joins state
        (lets.foldr (fun declaration code => .let declaration code) inner) outcome) :
    ∃ later : CertiLean.Runtime.State,
      ResetReuseEntryHeldCells directContext frame (masked' ++ owned') masked' indices' size
        token flag cells later ∧
      ObjectLocalsBoxed directContext (masked' ++ owned') later ∧
      CountsFit headroom later ∧
      Exec (Runtime.model primitives) joins later inner outcome := by
  induction chain generalizing state with
  | nil => exact ⟨state, holds, boxed, fits, execution⟩
  | cons valueShape arguments_eq reference objectTypes reorder keptMasked lengths fresh tokenFresh
      flagFresh _ restRun =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      obtain ⟨moved, movedBoxed⟩ := ResetReuseEntryHeldCells.constructorLetBoxed valueShape
        arguments_eq reference objectTypes reorder keptMasked (fun _ => lengths) fresh
        (fun other member => fresh other (List.mem_append_left _ member)) tokenFresh flagFresh
        named holds boxed evaluation
      have shaped := evaluation
      rw [valueShape] at shaped
      obtain ⟨values, -, rfl, rfl⟩ := EvalLet.referenceConstructor_eq reference shaped
      exact restRun (fun declaration member => literals declaration (List.mem_cons_of_mem _ member))
        (moved.perm List.perm_middle.symm)
        (movedBoxed.subset fun _ member => List.perm_middle.subset member)
        ((fits.allocateConstructor room _ _).write _ _) nextExecution
  | @natural declaration lets masked owned masked' owned' indices indices' literal valueShape
      range objectType fresh tokenFresh flagFresh _ restRun =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      obtain ⟨literalRefinement, -⟩ := (literals _ List.mem_cons_self).1 _ valueShape
      have moved := ResetReuseEntryHeldCells.naturalLet literalRefinement valueShape range fresh
        tokenFresh flagFresh holds evaluation
      have small : literal < CertiLean.Runtime.smallNatBound RuntimeLimits.lean64 := by
        rw [CertiLean.Runtime.smallNatBound_lean64]
        exact Nat.lt_trans range (by decide)
      have shaped := evaluation
      rw [valueShape] at shaped
      obtain ⟨rfl, rfl⟩ :=
        CertiLean.EmitC.Simulation.naturalImmediateSourceResult literalRefinement small shaped
      exact restRun (fun declaration member => literals declaration (List.mem_cons_of_mem _ member))
        moved
        ((boxed.write (localId := declaration.fvarId) (value := .tagged literal)
          fun same _ => by cases same).subset fun _ member => List.perm_middle.subset member)
        (fits.write _ _) nextExecution
  | scalar valueShape scalarLiteral localScalar fresh tokenFresh flagFresh _ restRun =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      obtain ⟨literalRefinement, -⟩ := (literals _ List.mem_cons_self).1 _ valueShape
      obtain ⟨rfl, unheaped⟩ :=
        scalarLiteralLet_unheaped literalRefinement valueShape scalarLiteral evaluation
      exact restRun (fun declaration member => literals declaration (List.mem_cons_of_mem _ member))
        ((holds.writeOwned fresh (fun other member => fresh other (List.mem_append_left _ member))
          tokenFresh flagFresh unheaped fun _ lookup => localScalar _ lookup).perm
          List.perm_middle.symm)
        ((boxed.write fun _ lookup => localScalar _ lookup).subset fun _ member =>
          List.perm_middle.subset member)
        (fits.write _ _) nextExecution
  | boxed valueShape fit objectType fresh tokenFresh flagFresh _ restRun =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      obtain ⟨rfl, rfl⟩ := valueShape.evalLet_result evaluation
      exact restRun (fun declaration member => literals declaration (List.mem_cons_of_mem _ member))
        ((holds.writeOwned fresh (fun other member => fresh other (List.mem_append_left _ member))
          tokenFresh flagFresh (by nofun) fun same _ => by cases same).perm
          List.perm_middle.symm)
        ((boxed.write fun same _ => by cases same).subset fun _ member =>
          List.perm_middle.subset member)
        (fits.write _ _) nextExecution

/-- **The source run of the `let`s at the entry of a reset block's body, at no open cell.** For
every program, frame, token, flag, size of the reuse cell, join environment and continuation
`inner`: every run of the `let`s of `ResetLets directContext token flag lets masked indices owned
masked' indices' owned'` followed by `inner`, from a state of `ResetReuseEntry` with the owned
locals `masked ++ owned` boxed and room for `headroom`, continues with a run of `inner` from a state
of `ResetReuseEntry` at `masked'` and `owned'`, with `masked' ++ owned'` boxed and room for
`headroom`: `resetLetsRunCells` at the empty list of cells. -/
theorem resetLetsRun {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary} {directContext : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {token flag : FVarId} {size headroom : Nat}
    {joins : JoinEnv} {inner : Code .impure}
    {outcome : ExecResult (Runtime.model primitives)} {lets : List (LetDecl .impure)}
    {masked owned masked' owned' : List FVarId} {indices indices' : List Nat}
    (room : 1 + headroom < 2 ^ 31)
    (chain : ResetLets directContext token flag lets masked indices owned masked' indices' owned')
    (literals : ResetLiterals primitives runtimeHeader lets)
    {state : CertiLean.Runtime.State}
    (holds : ResetReuseEntry directContext frame owned masked indices size token flag state)
    (boxed : ObjectLocalsBoxed directContext (masked ++ owned) state)
    (fits : CountsFit headroom state)
    (execution :
      Exec (Runtime.model primitives) joins state
        (lets.foldr (fun declaration code => .let declaration code) inner) outcome) :
    ∃ later : CertiLean.Runtime.State,
      ResetReuseEntry directContext frame owned' masked' indices' size token flag later ∧
      ObjectLocalsBoxed directContext (masked' ++ owned') later ∧
      CountsFit headroom later ∧
      Exec (Runtime.model primitives) joins later inner outcome :=
  resetLetsRunCells (cells := []) (fun _ member => nomatch member) room chain literals holds boxed
    fits execution

/-- **The source run of the stores of a fast reuse arm.** For every primitive set, join
environment, token `t`, target `r`, headroom and fact `armFact` along the arm that every object
store into the token keeps (`stored`): every run of the stores `(oset t[i] := y)*; jmp r t`
(`Source.Ownership.storedFields`) from a state of `armFact` with room for `headroom` continues with
a run of the jump `jmp r t` to the same outcome from a state of `armFact` at the jump with room for
`headroom`: the stores change no count (`HeapObject.withObjectField_header`). -/
theorem storedFieldsRun {primitives : Runtime.Primitives} {joins : JoinEnv} {t r : FVarId}
    {headroom : Nat} {armFact : Code .impure → CertiLean.Runtime.State → Prop}
    {outcome : ExecResult (Runtime.model primitives)}
    (stored :
      ∀ {index : Nat} {argument : Arg .impure} {next : Code .impure}
        {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value},
        armFact (.oset t index argument next) source → source.read t = some object →
          EvalArg (Runtime.model primitives) source argument value →
          CertiLean.Runtime.ObjectSet object index value source later → armFact next later) :
    ∀ {fuel : Nat} {code : Code .impure} {stores : List (Nat × Arg .impure)}
      {state : CertiLean.Runtime.State},
      Source.Ownership.storedFields t fuel code = some (stores, r) →
      armFact code state → CountsFit headroom state →
      Exec (Runtime.model primitives) joins state code outcome →
      ∃ (args : Array (Arg .impure)) (later : CertiLean.Runtime.State),
        args.toList = [.fvar t] ∧ armFact (.jmp r args) later ∧ CountsFit headroom later ∧
          Exec (Runtime.model primitives) joins later (.jmp r args) outcome
  | 0, _, _, _, parsed, _, _, _ => by simp [Source.Ownership.storedFields] at parsed
  | fuel + 1, _, _, state, parsed, holds, fits, execution => by
      rcases Source.Ownership.storedFields_succ_eq_some parsed with
        ⟨index, argument, next, rest, rfl, parsedNext, -⟩ | ⟨args, rfl, shape, -⟩
      · obtain ⟨object, value, later, read, evaluated, store, nextExecution⟩ :=
          (Exec.objectSet_iff _ _ _ _ _ _ _ _).mp execution
        have store : CertiLean.Runtime.ObjectSet object index value state later := store
        have fitsLater : CountsFit headroom later := by
          cases store with
          | constructor lookup _ _ _ =>
              exact fits.replaceObject
                ((CertiLean.Runtime.HeapObject.withObjectField_header _ _ _).symm ▸
                  fits _ _ lookup)
        exact storedFieldsRun stored parsedNext (stored holds read evaluated store) fitsLater
          nextExecution
      · exact ⟨args, state, shape, holds, fits, execution⟩

/-- **The source run of the scalar stores of a slow reuse arm.** For every primitive set, join
environment, new local `a`, target `r`, headroom and fact `allocatedFact` that every scalar and
machine-word store keeps (`scalarFact`, `usizeFact`): every run of the stores
`(sset a[i, offset] := y | uset a[i] := y)*; jmp r a` (`Source.Ownership.storedScalars`) from a
state of `allocatedFact` with room for `headroom` continues with a run of the jump `jmp r a` to the
same outcome from a state of `allocatedFact` with room for `headroom` (`CountsFit.scalarSet`,
`CountsFit.usizeSet`). -/
theorem storedScalarsRun {primitives : Runtime.Primitives} {joins : JoinEnv} {a r : FVarId}
    {headroom : Nat} {allocatedFact : CertiLean.Runtime.State → Prop}
    {outcome : ExecResult (Runtime.model primitives)}
    (scalarFact :
      ∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
        {wordIndex offset : Nat} {type : Expr},
        allocatedFact source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder object wordIndex offset value type
              source later →
            allocatedFact later)
    (usizeFact :
      ∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
        {index : Nat},
        allocatedFact source →
          CertiLean.Runtime.USizeSet object index value source later → allocatedFact later) :
    ∀ {fuel : Nat} {code : Code .impure}
      {scalars : List (Option Source.Ownership.Slot × FVarId)}
      {state : CertiLean.Runtime.State},
      Source.Ownership.storedScalars a fuel code = some (scalars, r) →
      allocatedFact state → CountsFit headroom state →
      Exec (Runtime.model primitives) joins state code outcome →
      ∃ (args : Array (Arg .impure)) (later : CertiLean.Runtime.State),
        args.toList = [.fvar a] ∧ allocatedFact later ∧ CountsFit headroom later ∧
          Exec (Runtime.model primitives) joins later (.jmp r args) outcome
  | 0, _, _, _, parsed, _, _, _ => by simp [Source.Ownership.storedScalars] at parsed
  | fuel + 1, _, _, state, parsed, holds, fits, execution => by
      rcases Source.Ownership.storedScalars_succ_eq_some parsed with
        ⟨index, offset, valueId, type, next, rest, rfl, parsedNext, -⟩ |
          ⟨index, valueId, next, rest, rfl, parsedNext, -⟩ | ⟨args, rfl, shape, -⟩
      · obtain ⟨object, value, later, -, -, store, nextExecution⟩ :=
          (Exec.scalarSet_iff _ _ _ _ _ _ _ _ _ _).mp execution
        have store : CertiLean.Runtime.ScalarSet primitives.byteOrder object index offset value
            type state later := store
        exact storedScalarsRun scalarFact usizeFact parsedNext (scalarFact holds store)
          (fits.scalarSet store) nextExecution
      · obtain ⟨object, value, later, -, -, store, nextExecution⟩ :=
          (Exec.usizeSet_iff _ _ _ _ _ _ _ _).mp execution
        have store : CertiLean.Runtime.USizeSet object index value state later := store
        exact storedScalarsRun scalarFact usizeFact parsedNext (usizeFact holds store)
          (fits.usizeSet store) nextExecution
      · exact ⟨args, state, shape, holds, fits, execution⟩

/-- **The source run of a jump to a reuse join point.** For every primitive set, join environment,
join declaration `reuseJoin`, arguments, headroom and facts `jumpFact` and `bodyFact`: every run of
`jmp r args` with `r` the name of `reuseJoin`, in the join environment that contains `reuseJoin`,
from a state of `jumpFact` with room for `headroom`, is a run of the body of `reuseJoin` to the same
outcome from a state with room for `headroom` (`bindParams_keeps`) that meets `bodyFact` when the
binding of the parameters of `reuseJoin` gives it from `jumpFact` (`bound`). -/
theorem reuseJumpRun {primitives : Runtime.Primitives} {joins : JoinEnv}
    {reuseJoin : FunDecl .impure} {target : FVarId} {args : Array (Arg .impure)} {headroom : Nat}
    {jumpFact bodyFact : CertiLean.Runtime.State → Prop}
    {outcome : ExecResult (Runtime.model primitives)} {state : CertiLean.Runtime.State}
    (target_eq : target = reuseJoin.fvarId)
    (bound :
      ∀ {state boundState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value},
        jumpFact state → EvalArgs (Runtime.model primitives) state args.toList values →
          bindParams (Runtime.model primitives) reuseJoin.params.toList values state =
            some boundState →
          bodyFact boundState)
    (holds : jumpFact state) (fits : CountsFit headroom state)
    (execution :
      Exec (Runtime.model primitives) (joins.insert reuseJoin) state (.jmp target args)
        outcome) :
    ∃ bodyState : CertiLean.Runtime.State, bodyFact bodyState ∧ CountsFit headroom bodyState ∧
      Exec (Runtime.model primitives) (joins.insert reuseJoin) bodyState reuseJoin.value
        outcome := by
  obtain ⟨declaration, values, boundState, lookup, evaluated, binding, bodyExecution⟩ :=
    (Exec.jump_iff _ _ _ _ _ _).mp execution
  have found : joins.insert reuseJoin target = some reuseJoin := by
    rw [target_eq]
    simp [JoinEnv.insert]
  obtain rfl := Option.some.inj (lookup.symm.trans found)
  exact ⟨boundState, bound holds evaluated binding,
    (bindParams_keeps (holds := CountsFit headroom) (keeps := fun _ _ => True)
      (fun _ => trivial) (fun _ _ => trivial) (fun _ _ fits => ⟨fits.write _ _, trivial⟩)
      binding fits).1,
    bodyExecution⟩

/-- **The source run of a reuse block up to the body of its join point.** For every primitive
set, join environment, token `t`, flag `f`, reuse switch `sw` that `reuseSwitchOf? fuel t` reads
from `alternatives`, join declaration `reuseJoin` that its arms jump to (`target`), headroom with
room for the count of a new object (`room`) and facts `fact`, `armFact`, `allocatedFact` and
`bodyFact` with the premises of `countedReuseJoinTailRecursiveWith` on the source side (the arm the
tag of `f` selects meets `armFact`, the tag and object stores of the fast arm keep it, the
allocation of the slow arm reaches `allocatedFact`, its scalar stores keep it, and the binding of
the parameter of `reuseJoin` at each jump gives `bodyFact`): every run of
`jp reusejp z := body; cases f ...` from a state of `fact` with room for `headroom` is a run of
`body` to the same outcome from a state of `bodyFact` with room for `headroom`, in the join
environment that contains `reuseJoin`. The fast arm is `storedFieldsRun` after the optional tag
set, the slow arm `CountsFit.allocateConstructor` and `storedScalarsRun`, and both jumps
`reuseJumpRun`. -/
theorem reuseJoinRun {primitives : Runtime.Primitives} {joins : JoinEnv} {fuel : Nat}
    {t flag : FVarId} {alternatives : List (Alt .impure)} {sw : Source.Ownership.ReuseSwitch}
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr} {headroom : Nat}
    {fact allocatedFact bodyFact : CertiLean.Runtime.State → Prop}
    {armFact : Code .impure → CertiLean.Runtime.State → Prop}
    {outcome : ExecResult (Runtime.model primitives)}
    (switch : Source.Ownership.reuseSwitchOf? fuel t alternatives = some sw)
    (target : sw.target = reuseJoin.fvarId)
    (reference : ¬(sw.info.size = 0 && sw.info.usize = 0 && sw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31)
    (armsFact :
      ∀ {source : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value} {tag : Nat}
        {code : Code .impure}, fact source → source.read flag = some value →
          value.caseTag? source = some tag → selectAlt? tag alternatives = some code →
            armFact code source)
    (tagged :
      ∀ {tag : Nat} {code : Code .impure} {source later : CertiLean.Runtime.State}
        {value : CertiLean.Runtime.Value},
        armFact (.setTag t tag code) source → source.read t = some value →
          CertiLean.Runtime.SetTag value tag source later → armFact code later)
    (stored :
      ∀ {index : Nat} {argument : Arg .impure} {next : Code .impure}
        {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value},
        armFact (.oset t index argument next) source → source.read t = some object →
          EvalArg (Runtime.model primitives) source argument value →
          CertiLean.Runtime.ObjectSet object index value source later → armFact next later)
    (allocated :
      ∀ {next : Code .impure} {state evaluatedState : CertiLean.Runtime.State}
        {value : CertiLean.Runtime.Value},
        armFact (.let sw.alloc next) state →
          EvalLet (Runtime.model primitives) state sw.alloc.type sw.alloc.value evaluatedState
              value →
            allocatedFact ((Runtime.model primitives).write evaluatedState sw.alloc.fvarId value))
    (scalarFact :
      ∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
        {wordIndex offset : Nat} {type : Expr},
        allocatedFact source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder object wordIndex offset value type
              source later →
            allocatedFact later)
    (usizeFact :
      ∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
        {index : Nat},
        allocatedFact source →
          CertiLean.Runtime.USizeSet object index value source later → allocatedFact later)
    (fastBound :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar t] →
        ∀ {state boundState : CertiLean.Runtime.State}
          {values : List CertiLean.Runtime.Value},
          armFact (.jmp sw.target args) state →
          EvalArgs (Runtime.model primitives) state args.toList values →
          bindParams (Runtime.model primitives) reuseJoin.params.toList values state =
            some boundState →
          bodyFact boundState)
    (slowBound :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar sw.alloc.fvarId] →
        ∀ {state boundState : CertiLean.Runtime.State}
          {values : List CertiLean.Runtime.Value},
          allocatedFact state →
          EvalArgs (Runtime.model primitives) state args.toList values →
          bindParams (Runtime.model primitives) reuseJoin.params.toList values state =
            some boundState →
          bodyFact boundState)
    {state : CertiLean.Runtime.State} (holds : fact state) (fits : CountsFit headroom state)
    (execution :
      Exec (Runtime.model primitives) joins state
        (.jp reuseJoin (.cases (.mk typeName resultType flag ⟨alternatives⟩))) outcome) :
    ∃ bodyState : CertiLean.Runtime.State, bodyFact bodyState ∧ CountsFit headroom bodyState ∧
      Exec (Runtime.model primitives) (joins.insert reuseJoin) bodyState reuseJoin.value
        outcome := by
  replace execution := (Exec.joinPoint_iff _ _ _ _ _ _).mp execution
  obtain ⟨value, tag, body, read, tagRead, selection, bodyExecution⟩ :=
    (Exec.cases_iff _ _ _ _ _).mp execution
  have armHolds := armsFact holds (by exact read)
    (by exact Runtime.Value.caseTag?_of_readTag? tagRead) (by exact selection)
  have selection : selectAlt? tag alternatives = some body := selection
  obtain ⟨fastInfo, slowInfo, fast, next, allocArgs, rfl, fastIndex, slowIndex, fastShape,
      valueShape, -, scalarsShape⟩ := Source.Ownership.reuseSwitchOf?_eq_some switch
  by_cases first : tag = 0
  · subst first
    simp [selectAlt?, findCtorBody?, fastIndex] at selection
    subst selection
    rcases fastShape with ⟨tagValue, code, rfl, -, parsed⟩ | ⟨-, parsed⟩
    · obtain ⟨object, middle, objectRead, set, codeExecution⟩ :=
        (Exec.setTag_iff _ _ _ _ _ _ _).mp bodyExecution
      have set : CertiLean.Runtime.SetTag object tagValue state middle := set
      have fitsMiddle : CountsFit headroom middle := by
        cases set with
        | constructor lookup _ => exact fits.replaceObject (fits _ _ lookup :)
      obtain ⟨args, later, shape, jumpHolds, laterFits, jumpExecution⟩ :=
        storedFieldsRun stored parsed (tagged armHolds objectRead set) fitsMiddle codeExecution
      exact reuseJumpRun target (fastBound shape) jumpHolds laterFits jumpExecution
    · obtain ⟨args, later, shape, jumpHolds, laterFits, jumpExecution⟩ :=
        storedFieldsRun stored parsed armHolds fits bodyExecution
      exact reuseJumpRun target (fastBound shape) jumpHolds laterFits jumpExecution
  · by_cases second : tag = 1
    · subst second
      simp [selectAlt?, findCtorBody?, fastIndex, slowIndex] at selection
      subst selection
      obtain ⟨evaluatedState, allocValue, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp bodyExecution
      have allocHolds := allocated armHolds evaluation
      have fitsAlloc : CountsFit headroom
          ((Runtime.model primitives).write evaluatedState sw.alloc.fvarId allocValue) := by
        have shaped := evaluation
        rw [valueShape] at shaped
        obtain ⟨values, -, rfl, rfl⟩ := EvalLet.referenceConstructor_eq reference shaped
        exact (fits.allocateConstructor room _ _).write _ _
      obtain ⟨args, later, shape, jumpHolds, laterFits, jumpExecution⟩ :=
        storedScalarsRun scalarFact usizeFact scalarsShape allocHolds fitsAlloc nextExecution
      exact reuseJumpRun target (slowBound shape) jumpHolds laterFits jumpExecution
    · simp [selectAlt?, findCtorBody?, findDefaultBody?, fastIndex, slowIndex, Ne.symm first,
        Ne.symm second] at selection

/-- **The source run of the reuse switch of a covered reset block on its owned locals.** For every
primitive set, frame, join environment, list of owned locals `held`, list of masked locals and
their positions, size of the reuse cell, token `t`, flag `f` and headroom with room for the count
of a new object (`room`): every run of `jp reusejp z := body; cases f ...`, whose `cases`
`reuseSwitchOf?` reads, whose arms jump to `reusejp`, with `held` the consumed locals and
`restOwned` up to order (`slowReorder`) and the stored locals, the kept masked locals of `pairs`
and `restOwned` up to order (`fastReorder`), from a state of `ResetReuseEntryHeld` at `held` with
room for `headroom`, is a run of `body` to the same outcome from a state of the covered fact of
`z :: restOwned` with room for `headroom`, in the join environment that contains `reuseJoin`. It
is `reuseJoinRun` at the arm facts of `countedHeldReuseJoinKeptRecursiveWith` at no open cell. -/
theorem reuseHeldRun {primitives : Runtime.Primitives} {directContext : Direct.Context}
    {joins : JoinEnv} {frame : List CertiLean.Runtime.Value} {held masked : List FVarId}
    {indices : List Nat} {size headroom : Nat} {token flag : FVarId}
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    {state : CertiLean.Runtime.State} {outcome : ExecResult (Runtime.model primitives)}
    (room : 1 + headroom < 2 ^ 31)
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel token alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : held.Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ masked.zip indices)
    (storedPositions : (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range size))
    (fastReorder : (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm held)
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (holds : ResetReuseEntryHeld directContext frame held masked indices size token flag state)
    (fits : CountsFit headroom state)
    (execution :
      Exec (Runtime.model primitives) joins state
        (.jp reuseJoin (.cases (.mk typeName resultType flag ⟨alternatives⟩))) outcome) :
    ∃ bodyState : CertiLean.Runtime.State,
      CoveredFact frame (z.fvarId :: restOwned) bodyState ∧ CountsFit headroom bodyState ∧
        Exec (Runtime.model primitives) (joins.insert reuseJoin) bodyState reuseJoin.value
          outcome := by
  obtain ⟨_, _, _, _, allocArgs, -, -, -, -, allocValue, argsEq, -⟩ :=
    Source.Ownership.reuseSwitchOf?_eq_some reuseSwitch
  obtain ⟨bodyState, bodyHolds, bodyFits, bodyExecution⟩ :=
    reuseJoinRun
      (fact := fun source => ResetReuseEntryHeld directContext frame held masked indices size
        token flag source)
      (armFact := fun code source => ∃ cell, reuseArmFact
        (ReuseCellsFact frame restOwned (pairs.map Prod.fst) (pairs.map Prod.snd) token
          cell [])
        (fun _ source => ResetCellsFact frame held [] [] source ∧
          ObjectLocalsBoxed directContext held source) code source)
      (allocatedFact := ResetCellsFact frame (rsw.alloc.fvarId :: restOwned) [] [])
      (bodyFact := ResetCellsFact frame (z.fvarId :: restOwned) [] [])
      reuseSwitch reuseTarget reference room
      (fun {source value tag code} holds read tagRead chosen => by
        rcases holds with ⟨cell, fields, flagRead, cellFact, tokenRead,
            ⟨object, usizeFields, scalarBytes, lookup, payload⟩, maskedReads, nonScalar,
            length⟩ |
          ⟨flagRead, covered, boxed⟩
        · cases flagRead.symm.trans read
          have tagZero : tag = 0 := (Option.some.inj tagRead).symm
          have keptReads :
              (pairs.map Prod.fst).map source.read =
                (pairs.map Prod.snd).map (fun index => fields[index]?) := by
            rw [List.map_map, List.map_map]
            exact List.map_congr_left fun pair member =>
              map_eq_of_mem_zip maskedReads pair (keptPairs pair member)
          have present :
              ∀ value ∈ ([] : List CertiLean.Runtime.Value) ++
                  (pairs.map Prod.fst).filterMap source.read,
                CertiLean.Source.Ownership.Invariant.PresentValue source value := by
            intro value member
            rw [List.nil_append] at member
            obtain ⟨id, idMember, readId⟩ := List.mem_filterMap.mp member
            obtain ⟨⟨first, second⟩, pairMember, rfl⟩ := List.mem_map.mp idMember
            have inZip := keptPairs _ pairMember
            have field : source.read first = fields[second]? :=
              map_eq_of_mem_zip maskedReads _ inZip
            have heldMember : first ∈ held :=
              fastReorder.subset (List.mem_append_right _ (List.mem_append_left _
                (List.mem_map.mpr ⟨_, pairMember, rfl⟩)))
            cases value with
            | tagged _ => trivial
            | heap address =>
                exact cellFact.live address (List.mem_append_left _
                  (List.mem_filterMap.mpr ⟨first, List.mem_cons_of_mem _ heldMember, readId⟩))
            | scalar scalar =>
                rw [readId] at field
                exact (nonScalar _ (List.mem_of_getElem? field.symm) scalar rfl).elim
          exact ⟨cell, reuseArmFact_select reuseSwitch
            (fun _ rest parsed => ⟨reuseFuel, rsw.stores, rsw.target, [], fields, [], parsed,
              tokenRead, ⟨object, usizeFields, scalarBytes, lookup, payload⟩,
              FieldPositions.of_reads keptReads (by rw [length]; exact storedPositions),
              cellFact.perm ((fastReorder.symm.cons token).filterMap _), present⟩)
            (fun one => absurd (tagZero.symm.trans one) (by decide)) chosen⟩
        · cases flagRead.symm.trans read
          have tagOne : tag = 1 := (Option.some.inj tagRead).symm
          exact ⟨0, reuseArmFact_select reuseSwitch
            (fun zero => absurd (tagOne.symm.trans zero) (by decide))
            (fun _ rest => ⟨covered, boxed⟩) chosen⟩)
      (fun holds read set => by
        obtain ⟨cell, holds⟩ := holds
        exact ⟨cell, reuseArmFact_setTag holds read set⟩)
      (fun {index argument next source later object value} holds read evaluated store => by
        obtain ⟨cell, holds⟩ := holds
        cases argument with
        | erased =>
            obtain rfl := EvalArg.erased_value evaluated
            exact ⟨cell, reuseArmFact_objectSetErased holds read store⟩
        | fvar valueId =>
            exact ⟨cell, reuseArmFact_objectSet holds read (EvalArg.fvar_read evaluated)
              (fun _ member => nomatch member) store⟩
        | type _ impure => cases impure)
      (fun holds evaluation => by
        obtain ⟨_, covered, boxed⟩ := holds
        exact ResetCellsFact.constructorLet allocValue (argsEq.symm.trans consumedArgs) reference
          consumedTypes slowReorder allocFresh covered (fun _ member => nomatch member) boxed
          evaluation)
      (fun holds step => holds.scalarSet step)
      (fun holds step => holds.usizeSet step)
      (fun {args} shape {state boundState values} holds evaluated bound => by
        obtain ⟨cell, holds⟩ := holds
        rw [reuseParams] at bound
        have fast : ReuseCellsFact frame restOwned (pairs.map Prod.fst) (pairs.map Prod.snd)
            token cell [] (.jmp rsw.target args) state := holds
        exact ResetCellsFact.bindMove
          (fast.toCellsFact (fun member => nomatch member)
            (CertiLean.Runtime.State.CellsOwnedBy.of_exclusive fun _ member => nomatch member))
          shape zFresh evaluated bound)
      (fun {args} shape {state boundState values} holds evaluated bound => by
        rw [reuseParams] at bound
        exact ResetCellsFact.bindMove holds shape zFresh evaluated bound)
      holds fits execution
  exact ⟨bodyState, ResetCellsFact.nil_iff.mp bodyHolds, bodyFits, bodyExecution⟩

/-- **The source run of a covered reset block with a reuse body up to that body.** For every
primitive set whose decrements refine the concrete ones, program, frame, join environment, list of
owned locals and headroom with room for the count of a new object (`room`): every run of the
reset block `jp resetjp t f := (lets; jp reusejp z := body; cases f ...); next` with the source
premises of the `resetReuse` case of `CoveredJoinsReadyWith` (the reset switch `sw` that
`resetSwitchOf?` reads from `next`, the `let`s of `ResetLets`, the reuse switch `rsw` that
`reuseSwitchOf?` reads, whose arms jump to `reusejp`, and the locals and positions of its arms),
from a state of the entry fact of that case (the covered fact of `x` and the owned locals, the field
positions of the reset and the boxed owned locals) with room for `headroom + masked.length`, is a
run of `body` to the same outcome from a state of the covered fact of `z :: restOwned` with room for
`headroom`, in the join environment that contains both join declarations. It is `resetEntryRun`,
then `resetLetsRun`, then `reuseHeldRun` at the owned locals `masked' ++ owned'`. -/
theorem resetReuseRun {primitives : Runtime.Primitives}
    (refinement : CertiLean.Runtime.DecrementRefinement primitives)
    {runtimeHeader : Program.HeaderBoundary} {directContext : Direct.Context} {joins : JoinEnv}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    {headroom : Nat} {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    {lets : List (LetDecl .impure)} {masked' owned' : List FVarId} {indices' : List Nat}
    {state : CertiLean.Runtime.State} {outcome : ExecResult (Runtime.model primitives)}
    (room : 1 + headroom < 2 ^ 31)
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
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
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
    (holds : CoveredFact frame (sw.origin :: owned) state ∧
      ResetPositions sw.origin sw.released sw.masked indices state ∧
      ObjectLocalsBoxed directContext (sw.masked ++ owned) state)
    (fits : CountsFit (headroom + sw.masked.length) state)
    (execution : Exec (Runtime.model primitives) joins state (.jp decl next) outcome) :
    ∃ bodyState : CertiLean.Runtime.State,
      CoveredFact frame (z.fvarId :: restOwned) bodyState ∧ CountsFit headroom bodyState ∧
        Exec (Runtime.model primitives) ((joins.insert decl).insert reuseJoin) bodyState
          reuseJoin.value outcome := by
  obtain ⟨atEntry, entry, boxed, -, entryFits, entryExecution⟩ :=
    resetEntryRun refinement switch params typed releasedFresh checkReleased checkFresh
      tokenFresh flagFresh distinct holds fits execution
  rw [value] at entryExecution
  obtain ⟨later, laterEntry, -, laterFits, laterExecution⟩ :=
    resetLetsRun room chain literals entry boxed entryFits entryExecution
  exact reuseHeldRun room reuseSwitch reuseTarget reuseParams reference consumedArgs consumedTypes
    slowReorder allocFresh keptPairs storedPositions fastReorder zFresh laterEntry laterFits
    laterExecution

end CertiLean.CompCert.V318.Concrete.Runtime

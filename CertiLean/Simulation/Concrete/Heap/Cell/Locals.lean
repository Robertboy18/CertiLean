/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Cell.Call

/-!
# Calls do not read the caller's locals

A closed call enters its callee with no locals (`Source.Model.enter`) and returns with the
caller's locals (`Source.Model.leave`), and no modeled extern reads or writes a local. So a closed
call runs the same from the state with any other locals, and a counted C run of a call sees only
the heaps and the frontiers of its source states. This file proves it for every program, state,
callee, argument list and locals:

* `CallIgnoresLocals call`: every step of `call` runs with any locals in place of those of its
  two states.
* `LiteralEvaluation.withLocals`, `DecrementNonfinal.withLocals`, and in `Source.Model`
  `IntReps.withLocals`, `IntResult.withLocals`, `IntOfNatResult.withLocals`,
  `IntOp.Result.withLocals`, `NatModResult.withLocals`, `NatAbsKept.withLocals`: the parts of the
  modeled externs run with any locals.
* `Source.Model.prim_ignoresLocals`: the modeled externs (`Prim`) ignore the locals.
* `closedCall_ignoresLocals`: the closed calls of every program over calls that ignore the locals
  ignore them.
* `Source.Model.prims_closeCallsAt_ignoresLocals`: the closed calls over the modeled externs
  ignore the locals.
* `Source.Model.prims_closeCallsAt_compactCallAt`: `prims_closeCallsAt_compactCall` for every
  state at `CellOut`, also when a local reads the cell: the renamed call runs from the compact
  state with no locals.
* `CountedClightCallRun.ofSameHeap`: a counted C run holds for all source states with the same
  heaps and frontiers.
* `CountedClightCallRun.ofCompactCall`: every closed call beside a cell at `CellOut`, whatever
  its locals, has a counted C run when every closed call of the callee from the compact state
  with no locals has one.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean (FVarId)

/-- `CallIgnoresLocals call`: every step of `call` from `state` to `state'` is also a step from
`state` with the locals `locals` to `state'` with the same locals, for all locals. -/
def CallIgnoresLocals (call : Lean.Name → List Value → State → State → Value → Prop) : Prop :=
  ∀ ⦃callee : Lean.Name⦄ ⦃arguments : List Value⦄ ⦃state state' : State⦄ ⦃result : Value⦄,
    call callee arguments state state' result →
    ∀ locals : FVarId → Option Value,
      call callee arguments { state with locals } { state' with locals } result

/-- A literal evaluation runs with any locals in place of those of its states. -/
theorem LiteralEvaluation.withLocals {limits : RuntimeLimits}
    {literal : Lean.Compiler.LCNF.LitValue} {state state' : State} {result : Value}
    (step : LiteralEvaluation limits literal state state' result)
    (locals : FVarId → Option Value) :
    LiteralEvaluation limits literal { state with locals } { state' with locals } result := by
  cases step with
  | natImmediate small => exact .natImmediate small
  | natMPZ large => exact .natMPZ large
  | string => exact .string
  | uint8 => exact .uint8
  | uint16 => exact .uint16
  | uint32 => exact .uint32
  | uint64 => exact .uint64
  | usize => exact .usize

/-- A non-final decrement runs with any locals in place of those of its states. -/
theorem DecrementNonfinal.withLocals {value : Value} {check persistent : Bool}
    {knownObjects : Option Nat} {state state' : State}
    (step : DecrementNonfinal value check persistent knownObjects state state')
    (locals : FVarId → Option Value) :
    DecrementNonfinal value check persistent knownObjects { state with locals }
      { state' with locals } := by
  cases step with
  | persistent => exact .persistent _ _ _ _
  | taggedChecked => exact .taggedChecked _ _ _
  | heap lookup decrement => exact .heap lookup decrement

/-- **The closed calls ignore the locals**, for every program and every primitives whose calls
ignore them: the body of a callee runs from `Source.Model.enter`, which clears the locals, and
`Source.Model.leave` puts back those of the caller. -/
theorem closedCall_ignoresLocals {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {primitives : Primitives} (calls : CallIgnoresLocals primitives.call) :
    CallIgnoresLocals (Source.closedCall (rt := model primitives) P primitives.call
      Source.Model.enter Source.Model.leave) := by
  intro callee arguments state state' result run
  refine (run (fun f vs (s s' : State) r =>
      Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
          Source.Model.leave f vs s s' r ∧
        ∀ locals : FVarId → Option Value,
          Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
            Source.Model.leave f vs { s with locals } { s' with locals } r) ?_ ?_).2
  · intro f vs s s' r step
    exact ⟨Source.closedCall_prim step, fun locals => Source.closedCall_prim (calls step locals)⟩
  · intro d mem body value vs s s₀ r s₁ bound exec
    have mono := Source.exec_mono
      (c := by
        exact Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
          Source.Model.leave)
      (by intro _ _ _ _ _ step; exact step.1) exec
    exact ⟨Source.closedCall_body (rt := model primitives) (prim := primitives.call)
        (enter := Source.Model.enter) (leave := Source.Model.leave) (s := s) (s₀ := s₀)
        (s₁ := s₁) mem value bound mono,
      fun locals => Source.closedCall_body (rt := model primitives) (prim := primitives.call)
        (enter := Source.Model.enter) (leave := Source.Model.leave)
        (s := ({ s with locals } : State)) (s₀ := s₀) (s₁ := s₁) mem value bound mono⟩

end CertiLean.Runtime

namespace CertiLean.Source.Model

open CertiLean.Runtime
open Lean (FVarId)

/-- Integer representations hold with any locals in place of those of the state. -/
theorem IntReps.withLocals {state : State} {integers : List Int} {values : List Value}
    (reps : IntReps state integers values) (locals : FVarId → Option Value) :
    IntReps { state with locals } integers values := by
  induction reps with
  | nil => exact .nil
  | cons first _ more => exact .cons first more

/-- A built `Int` result runs with any locals in place of those of its states. -/
theorem IntResult.withLocals {state state' : State} {i : Int} {result : Value}
    (built : IntResult state i state' result) (locals : FVarId → Option Value) :
    IntResult { state with locals } i { state' with locals } result := by
  rcases built with ⟨small, rfl, rfl⟩ | ⟨large, rfl, rfl⟩
  · exact .inl ⟨small, rfl, rfl⟩
  · exact .inr ⟨large, rfl, rfl⟩

/-- The result of `Int.ofNat` runs with any locals in place of those of its states. -/
theorem IntOfNatResult.withLocals {state state' : State} {n : Nat} {value result : Value}
    (built : IntOfNatResult state n value state' result) (locals : FVarId → Option Value) :
    IntOfNatResult { state with locals } n value { state' with locals } result := by
  rcases built with ⟨range, rfl, rfl⟩ | ⟨low, high, rfl, rfl⟩
  · exact .inl ⟨range, rfl, rfl⟩
  · exact .inr ⟨low, high, rfl, rfl⟩

/-- The result of an `Int` step runs with any locals in place of those of its states. -/
theorem IntOp.Result.withLocals {op : IntOp} {values : List Value} {state state' : State}
    {i : Int} {result : Value} (built : op.Result values state i state' result)
    (locals : FVarId → Option Value) :
    op.Result values { state with locals } i { state' with locals } result := by
  unfold IntOp.Result at built ⊢
  split at built
  next retained =>
    exact ⟨built.1, built.2.withLocals locals⟩
  next retained =>
    exact IntResult.withLocals built locals

/-- The result of `Nat.mod` runs with any locals in place of those of its states. -/
theorem NatModResult.withLocals {dividend divisor : Value} {state state' : State} {n : Nat}
    {result : Value} (built : NatModResult dividend divisor state n state' result)
    (locals : FVarId → Option Value) :
    NatModResult dividend divisor { state with locals } n { state' with locals } result := by
  unfold NatModResult at built ⊢
  split at built
  next retained =>
    exact ⟨built.1, built.2.withLocals locals⟩
  next retained =>
    exact LiteralEvaluation.withLocals built locals

/-- The reference that `lean_nat_abs` takes and drops runs with any locals in place of those of
its states. -/
theorem NatAbsKept.withLocals {i : Int} {value : Value} {state kept : State}
    (step : NatAbsKept i value state kept) (locals : FVarId → Option Value) :
    NatAbsKept i value { state with locals } { kept with locals } := by
  cases value with
  | heap address =>
      change (if 0 ≤ i then ∃ middle, Increment (.heap address) 1 true false state middle ∧
        DecrementNonfinal (.heap address) true false none middle kept else kept = state) at step
      show if 0 ≤ i then ∃ middle, Increment (.heap address) 1 true false { state with locals }
          middle ∧ DecrementNonfinal (.heap address) true false none middle { kept with locals }
        else ({ kept with locals } : State) = { state with locals }
      by_cases nonnegative : 0 ≤ i
      · simp only [nonnegative, ↓reduceIte] at step ⊢
        obtain ⟨middle, increment, drop⟩ := step
        exact ⟨{ middle with locals }, increment.withLocals locals, drop.withLocals locals⟩
      · simp only [nonnegative, ↓reduceIte] at step ⊢
        subst step
        rfl
  | tagged _ | scalar _ =>
      change kept = state at step
      subst step
      exact rfl

/-- **The modeled externs ignore the locals**, for every extern: every step of `Prim` reads its
arguments through the heap (`NatRep`, `IntRep`) and the words of scalars, and changes only the
heap and the frontier. -/
theorem prim_ignoresLocals : CallIgnoresLocals Prim := by
  intro name arguments state state' result step locals
  induction step with
  | natAdd ha hb hr => exact .natAdd ha hb (hr.withLocals locals)
  | natSub ha hb hr => exact .natSub ha hb (hr.withLocals locals)
  | natMul ha hb hr => exact .natMul ha hb (hr.withLocals locals)
  | natDecEq ha hb => exact .natDecEq ha hb
  | natDecLt ha hb => exact .natDecLt ha hb
  | natDecLe ha hb => exact .natDecLe ha hb
  | intDecEq ha hb => exact .intDecEq ha hb
  | intDecLt ha hb => exact .intDecLt ha hb
  | intDecLe ha hb => exact .intDecLe ha hb
  | intOfNat ha hr => exact .intOfNat ha (hr.withLocals locals)
  | intArith reps eval hr => exact .intArith (reps.withLocals locals) eval (hr.withLocals locals)
  | usizeToNat small => exact .usizeToNat small
  | uint64ToNat small => exact .uint64ToNat small
  | uintToNat named word => exact .uintToNat named word
  | uintOfNat named small => exact .uintOfNat named small
  | intOfInt named small => exact .intOfInt named small
  | uintOfBitVec named small => exact .uintOfBitVec named small
  | @objTagNat _ _ value _ read => cases value <;> exact .objTagNat read
  | row found => exact .row found
  | cAlias named other _ more => exact .cAlias named other more
  | natDiv ha hb hr => exact .natDiv ha hb (hr.withLocals locals)
  | natLand ha hb hr => exact .natLand ha hb (hr.withLocals locals)
  | natLor ha hb hr => exact .natLor ha hb (hr.withLocals locals)
  | natXor ha hb hr => exact .natXor ha hb (hr.withLocals locals)
  | natShiftRight ha hb guard hr => exact .natShiftRight ha hb guard (hr.withLocals locals)
  | natMod ha hb hr => exact .natMod ha hb (hr.withLocals locals)
  | intNatAbs ha hk hr => exact .intNatAbs ha (hk.withLocals locals) (hr.withLocals locals)

/-- **The closed calls over the modeled externs ignore the locals**, for every program and every
arities of the partial applications: the calls of `prims.closeCallsAt globals P`. -/
theorem prims_closeCallsAt_ignoresLocals (globals : GlobalInfo)
    (P : List (Lean.Compiler.LCNF.Decl .impure)) :
    CallIgnoresLocals (prims.closeCallsAt globals P).call :=
  closedCall_ignoresLocals (P := P) (primitives := prims.withPartialApply globals)
    prim_ignoresLocals

/-- **A closed call beside a cell runs from the compact state, whatever the locals**, for every
program, every arities of the partial applications, every state at `CellOut` (a local may read
the cell), every callee and all arguments other than `.heap cell`: the call runs from the state
without the cell to an outcome without the cell whose heap with the object put back and frontier
are those of the outcome of the call, and from the compact state with no locals on the renamed
arguments to the renamed result, with the two outcomes related and a result other than
`.heap cell`. It is `prims_closeCallsAt_compactCall` at the state with no locals. -/
theorem prims_closeCallsAt_compactCallAt (globals : GlobalInfo)
    (P : List (Lean.Compiler.LCNF.Decl .impure)) {callee : Lean.Name} {arguments : List Value}
    {state state' : State} {result : Value} {cell : Address} {object : HeapObject}
    (out : state.CellOut cell object) (away : ∀ value ∈ arguments, value ≠ .heap cell)
    (run : (prims.closeCallsAt globals P).call callee arguments state state' result) :
    ∃ erased' compact', (prims.closeCallsAt globals P).call callee
        (arguments.map (Value.rename (compactAddress cell)))
        { (state.eraseObject cell).compactCell cell with locals := fun _ => none } compact'
        (result.rename (compactAddress cell)) ∧
      State.HeapRenamedOn (compactAddress cell) (· ≠ cell) erased' compact' ∧
      result ≠ .heap cell ∧ erased'.heap cell = none ∧ state.next ≤ erased'.next ∧
      state'.heap = erased'.heap.insert cell object ∧ state'.next = erased'.next := by
  have cleared : State.CellOut { state with locals := fun _ => none } cell object :=
    ⟨out.lookup, out.belowNext, out.edges, out.synchronous⟩
  obtain ⟨erased', compact', compactRun, renamed, resultAway, gone, nextLe, restored⟩ :=
    prims_closeCallsAt_compactCall globals P cleared (fun _ none => nomatch none) away
      (prims_closeCallsAt_ignoresLocals globals P run fun _ => none)
  have heap_eq := congrArg State.heap restored
  have next_eq := congrArg State.next restored
  exact ⟨erased', compact', compactRun, renamed, resultAway, gone, nextLe, heap_eq, next_eq⟩

end CertiLean.Source.Model

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.Runtime (compactAddress)

/-- A counted C run holds for all source states with the same heaps and frontiers as its own, for
every program, runtime, function, result predicate, pair of headrooms, argument list and result:
`AllocationStateRelation` and `CountsReady` read only the heap and the frontier of a source
state. -/
theorem CountedClightCallRun.ofSameHeap {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function} {resultTyped : Runtime.Value → Prop}
    {headroom finalHeadroom : Nat} {arguments : List Runtime.Value}
    {state finalState other otherFinal : Runtime.State} {result : Runtime.Value}
    (run : CountedClightCallRun program runtime projectionIds function resultTyped headroom
      finalHeadroom arguments state finalState result)
    (heap_eq : other.heap = state.heap) (next_eq : other.next = state.next)
    (finalHeap_eq : otherFinal.heap = finalState.heap)
    (finalNext_eq : otherFinal.next = finalState.next) :
    CountedClightCallRun program runtime projectionIds function resultTyped headroom
      finalHeadroom arguments other otherFinal result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation counts valid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, grown, preserved,
      finalRelation, finalCounts, valueRelation, typed⟩ :=
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary (relation.ofSameHeap heap_eq.symm next_eq.symm)
      (fun address object found => counts address object (by rw [heap_eq]; exact found))
      valid related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, grown, preserved,
    finalRelation.ofSameHeap finalHeap_eq finalNext_eq,
    fun address object found => finalCounts address object (by rw [← finalHeap_eq]; exact found),
    valueRelation, typed⟩

/-- **A closed call beside a cell has a counted C run, whatever the locals**, for every program,
every arities of the partial applications, C function, generated type, pair of headrooms with less
room after the return, state at `CellOut` (a local may read the cell), callee and arguments other
than `.heap cell`: when every closed call of the callee on the renamed arguments from the compact
state with no locals has a counted C run, so has every closed call from the state with the cell.
The premise is about the compact state only, where the block of the cell is out of the world. -/
theorem CountedClightCallRun.ofCompactCall (globals : GlobalInfo)
    (P : List (Lean.Compiler.LCNF.Decl .impure)) {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function} {type : Lean.Expr} {headroom finalHeadroom : Nat}
    {state : CertiLean.Runtime.State} {cell : CertiLean.Runtime.Address}
    {object : CertiLean.Runtime.HeapObject} (out : state.CellOut cell object)
    {callee : Lean.Name} {values : List CertiLean.Runtime.Value}
    (other : ∀ value ∈ values, value ≠ .heap cell) (room : finalHeadroom ≤ headroom)
    (runs : ∀ after result,
      (Source.Model.prims.closeCallsAt globals P).call callee
          (values.map (CertiLean.Runtime.Value.rename (compactAddress cell)))
          { (state.eraseObject cell).compactCell cell with locals := fun _ => none } after
          result →
        CountedClightCallRun program runtime projectionIds function (GeneratedValueType · type)
          headroom finalHeadroom
          (values.map (CertiLean.Runtime.Value.rename (compactAddress cell)))
          { (state.eraseObject cell).compactCell cell with locals := fun _ => none } after
          result)
    {after : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : (Source.Model.prims.closeCallsAt globals P).call callee values state after result) :
    CountedClightCallRun program runtime projectionIds function (GeneratedValueType · type)
      headroom finalHeadroom values state after result := by
  obtain ⟨erased, compact, compactRun, renamed, resultAway, -, grown, heap_eq, next_eq⟩ :=
    Source.Model.prims_closeCallsAt_compactCallAt globals P out other step
  exact (CountedClightCallRun.expandCell out other renamed grown resultAway room
    GeneratedValueType.of_rename ((runs _ _ compactRun).ofSameHeap rfl rfl rfl rfl)).ofSameHeap
      rfl rfl heap_eq next_eq

end CertiLean.CompCert.V318.Concrete.Runtime

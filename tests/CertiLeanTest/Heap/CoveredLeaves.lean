/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Body.Covered.Check
import CertiLean.Tactic.Axioms
import CertiLean.Simulation.Concrete.Heap.Covered.Leaf
import CertiLean.Contract.Closure.Compare
import CertiLean.Simulation.Concrete.Heap.Covered.LeafLet
import CertiLean.Simulation.Concrete.Heap.Covered.Prim

section

/-!
# One object passed to two owned parameters of a covered call

A caller may pass one heap object to two owned parameters of a callee, after an increment that
gives it a second reference. The covered call outcome `CoveredCall` (`Heap/CoveredRun.lean`)
assumes `Entry (ownedArguments flags values ++ frame) state state`, whose `State.Covers` counts
the owned arguments with their multiplicity against the count of each object, so it admits this
call when the count is at least the number of owned roots at the object:

* `aliased_entry`: in the state `pairState 2`, whose heap holds one constructor object without
  fields at address 0 with count 2, the owned arguments of a call with two owned parameters on
  that object twice are at `Entry` (one example).
* `aliased_not_entry`: at count 1 they are not, since the two owned roots exceed the count.
* `aliasedCode_checked`: the body `inc p.1; let _x.2 := g p.1 p.1; return _x.2` passes
  `checkCoveredBody` on the owned local `p.1` within the budget 1, at a call check that gives the
  call two owned parameters on `p.1`: the `inc` adds a second copy of `p.1` to the owned locals and
  the call consumes both (`consumeOwned`), in every direct context, by one kernel evaluation.
  The call check is a stand-in, so this tests the bookkeeping of the check (one example);
  `checkCoveredBody_sound` gives `CoveredRunReady` only for call checks that are
  `CoveredCallsChecked`.
* `aliasedCall_rejected`: without the `inc`, the call consumes `p.1` twice from one copy, and
  the check fails.

The top-level placement of arguments by a heap image (`ImageArguments`) gives every object the
count 1, so the claim `CoveredModule.returning_of_imageArguments` asks the owned arguments to share
no object (`ImageUnshared`); the calls inside a covered module do not.
-/

namespace CertiLeanTest.Heap.AliasedCovered

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime
open CertiLean.Source.Ownership.Invariant
open CertiLean.CompCert.V318.Concrete.Runtime

/-- A constructor object without fields, with tag 0 and the single-threaded count `references`. -/
def cell (references : Nat) : HeapObject where
  header := { references := .singleThreaded references, tag := 0, other := 0 }
  payload := .constructor [] [] []

/-- The state without locals whose heap holds `cell references` at address 0 alone. -/
def pairState (references : Nat) : Runtime.State where
  locals := fun _ => none
  heap := Heap.empty.insert 0 (cell references)
  next := 1

/-- The owned arguments of a call of a callee with two owned parameters on the object at address
0 twice. -/
abbrev aliasedArguments : List Runtime.Value := ownedArguments [false, false] [.heap 0, .heap 0]

theorem aliasedArguments_eq : aliasedArguments = [.heap 0, .heap 0] := rfl

theorem pairState_heap_eq {references address : Nat} {object : HeapObject}
    (lookup : (pairState references).heap address = some object) :
    address = 0 ∧ object = cell references := by
  by_cases zero : address = 0
  · subst zero
    simp only [pairState, Heap.insert_self, Option.some.injEq] at lookup
    exact ⟨rfl, lookup.symm⟩
  · simp [pairState, Heap.insert, Heap.empty, zero] at lookup

/-- **One object at two owned roots is at `Entry` when its count is 2.** -/
theorem aliased_entry : Entry (aliasedArguments ++ []) (pairState 2) (pairState 2) := by
  refine Entry.refl ?_ ?_ ?_
  · intro address object lookup
    obtain ⟨rfl, -⟩ := pairState_heap_eq lookup
    decide
  · intro address object references lookup count
    obtain ⟨rfl, rfl⟩ := pairState_heap_eq lookup
    cases count
    decide
  · intro address member
    rw [aliasedArguments_eq, List.append_nil] at member
    have : address = 0 := by simpa using member
    subst this
    rfl

/-- At count 1 the two owned roots at the object exceed its count: no `Entry`. -/
theorem aliased_not_entry : ¬ Entry (aliasedArguments ++ []) (pairState 1) (pairState 1) := by
  intro entry
  have covers := entry.covers 0 (cell 1) 1 rfl rfl
  revert covers
  decide

/-- The local `p.1`. -/
abbrev pId : FVarId := uniqFVarId 1

/-- The call `let _x.2 := g p.1 p.1`. -/
abbrev callLet : LetDecl .impure where
  fvarId := uniqFVarId 2
  binderName := .num `_x 2
  type := .const `obj []
  value := .fap `g #[.fvar pId, .fvar pId]

/-- A call check that gives every call two owned parameters on `p.1` and the cost 0. -/
abbrev aliasedCall : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat) :=
  fun _ _ => some ([false, false], [pId, pId], 0)

/-- The body `inc p.1; let _x.2 := g p.1 p.1; return _x.2`. -/
abbrev aliasedCode : Code .impure :=
  .inc pId 1 true false (.let callLet (.return callLet.fvarId))

/-- The `inc` gives `p.1` a second owned copy, and the call consumes both. -/
theorem aliasedCode_checked (context : EmitC.Direct.Context) :
    checkCoveredBody context aliasedCall 3 1 [pId] aliasedCode = true := by
  rfl

/-- Without the `inc`, one owned copy of `p.1` cannot pay for two owned parameters. -/
theorem aliasedCall_rejected (context : EmitC.Direct.Context) :
    checkCoveredBody context aliasedCall 2 0 [pId] (.let callLet (.return callLet.fvarId)) =
      false := by
  rfl

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms aliased_entry aliased_not_entry aliasedCode_checked aliasedCall_rejected

end CertiLeanTest.Heap.AliasedCovered

end

section

/-!
# The premises of the covered `lean_dec_ref_known` step with big-number leaves

`LocatedEntryRelation.coveredLeafDecKnownCallRecursiveWith` asks of its further entry premise
`extra` a tie of the heap to a headed ghost (`ties`) and the five keeping laws `KeepsDecrement`,
`KeepsRelease`, `KeepsErase`, `KeepsFree` and `KeepsPreserveTarget`. Proved here, for every framed
ghost and every entry allocation: the tie `MpzTied ghost.headed entry` of the headed ghost has all
of them, so the step applies at that tie.

`CoveredRunReady.returnsAt` and `CoveredFact.decrement_kindHeap` ask of the payload kind of the
heap that it holds of every constructor payload and that the release cascade frees its payloads.
Proved here: the leaf kind `Payload.Leaf` of `State.LeafCascade` meets both, with big numbers
(`bigs = true`), so they apply at the heap of big-number leaves.

`LocatedEntryRelation.coveredKindCallLetRecursiveWith` at `Payload.Leaf` is the call `let` at
`LeafCovered`: proved here, its entry premise at that kind is the one of `LeafCovered`, by
definition.
-/

namespace CertiLeanTest.CoveredLeafKnown

open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The tie `MpzTied ghost.headed entry` of a framed ghost meets every premise on `extra` of
`LocatedEntryRelation.coveredLeafDecKnownCallRecursiveWith`. -/
example {ghost : MpzGhost} (framed : ghost.Framed) (entry : BlockAllocation) :
    (∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State},
        MpzTied ghost.headed entry allocation source memory →
          ghost.headed.Ties allocation source.heap memory) ∧
      KeepsDecrement (MpzTied ghost.headed entry) ∧ KeepsRelease (MpzTied ghost.headed entry) ∧
      KeepsErase (MpzTied ghost.headed entry) ∧ KeepsFree (MpzTied ghost.headed entry) ∧
      KeepsPreserveTarget (MpzTied ghost.headed entry) :=
  ⟨fun tied => tied.2, framed.headed.keepsDecrement entry, framed.headed.keepsRelease entry,
    MpzGhost.keepsErase _ entry, framed.headed.keepsFree entry,
    framed.headed.keepsPreserveTarget entry⟩

/-- The leaf kind `Payload.Leaf` holds of every constructor payload, and the release cascade with
big numbers frees its payloads: the kind premises of `CoveredRunReady.returnsAt`. -/
example :
    (∀ objectFields usizeFields scalarBytes,
      CertiLean.Runtime.Payload.Leaf (.constructor objectFields usizeFields scalarBytes)) ∧
      ∀ payload, CertiLean.Runtime.Payload.Leaf payload → payload.Cascades false true :=
  ⟨fun _ _ _ => .inl ⟨_, _, _, rfl⟩, fun _ payload =>
    payload.elim .inl fun big => .inr (.inr (.inl ⟨rfl, big⟩))⟩

/-- The entry premise of `LocatedEntryRelation.coveredKindCallLetRecursiveWith` at `Payload.Leaf`
is `LeafCovered` for the owned locals and the frame. -/
example (frame : List CertiLean.Runtime.Value) (owned : List Lean.FVarId) :
    (fun (_ : BlockAllocation) (state : CertiLean.Runtime.State) (_ : Memory.State) =>
      CertiLean.Runtime.LeafCovered (owned.filterMap state.read ++ frame) state) =
      fun _ state _ =>
        CertiLean.Runtime.OwnedLocalsCovered frame owned state ∧
          CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧
            state.KindHeap CertiLean.Runtime.Payload.Leaf :=
  rfl

end CertiLeanTest.CoveredLeafKnown

end

section

/-!
# Tests for the source side of an extern call `let` with big-number leaves

* `binaryPrims`: the source model's primitives whose calls are the `Source.Model.Prim` steps on two
  arguments; `binaryPrims_prim`: its calls meet the premise `prim` of `LeafCovered.primLet`.
* `operands_covered`: the state with two locals holding `2 ^ 62` is `LeafCovered` with no tokens.
* `natAdd_primLet`: `LeafCovered.primLet` at the `let y := Nat.add a b` of two locals holding
  `2 ^ 62`, whose sum is a fresh big number (one example).
* `natTablePrims`: the primitives whose calls are the steps of the table of the exported `Nat`
  runtime functions; `natGcd_primLet`: `LeafCovered.primLet` at the `let y := Nat.gcd a b` of the
  same locals, a call of `lean_nat_gcd` (one example).
-/
namespace CertiLeanTest.Heap.CoveredLeafLet

open Lean Lean.Compiler.LCNF CertiLean CertiLean.Runtime CertiLean.Source.Model

/-- The source model's primitives whose calls are the `Prim` steps on two arguments. -/
def binaryPrims : Primitives :=
  { prims with
    call := (fun name values state finalState result =>
      Prim name values state finalState result ∧ values.length = 2) }

/-- The calls of `binaryPrims` are `Prim` steps that never return their one argument. -/
theorem binaryPrims_prim (name : Name) :
    ∀ (values : List Value) (state finalState : State) (result : Value),
      binaryPrims.call name values state finalState result →
        Prim name values state finalState result ∧ ¬ (finalState = state ∧ values = [result]) :=
  fun _ _ _ _ ⟨step, two⟩ => ⟨step, fun ⟨_, single⟩ => by subst single; simp at two⟩

/-- The state with the locals `a` and `b` holding `2 ^ 62`. -/
def operands : State :=
  (State.empty.write ⟨`a⟩ (.tagged (2 ^ 62))).write ⟨`b⟩ (.tagged (2 ^ 62))

/-- `operands` is `LeafCovered` with no tokens: it has no object. -/
theorem operands_covered : LeafCovered [] operands :=
  have empty : LeafCovered [] State.empty :=
    ⟨⟨Source.Ownership.Invariant.Rel.refl _, fun _ _ h => by simp [State.empty, Heap.empty] at h,
        fun _ _ _ h => by simp [State.empty, Heap.empty] at h, fun _ h => by simp at h⟩,
      fun _ _ h => by simp [State.empty, Heap.empty] at h,
      fun _ _ h => by simp [State.empty, Heap.empty] at h⟩
  ⟨(empty.1.write _ _).write _ _, (empty.2.1.write _ _).write _ _, empty.2.2⟩

/-- `let y := Nat.add a b`. -/
def natAddLet : LetDecl .impure :=
  { fvarId := ⟨`y⟩, binderName := `y, type := mkConst ``Nat,
    value := .fap ``Nat.add #[.fvar ⟨`a⟩, .fvar ⟨`b⟩] }

/-- `LeafCovered.primLet` at `natAddLet` from `operands`, with no owned local and no frame: the
`let` allocates a big number and ends in a state where `y` is `LeafCovered`. -/
theorem natAdd_primLet :
    ∃ finalState result,
      EvalLet (model binaryPrims) operands natAddLet.type natAddLet.value finalState result ∧
        LeafCovered (([⟨`y⟩] : List FVarId).filterMap (finalState.write ⟨`y⟩ result).read ++ [])
          (finalState.write ⟨`y⟩ result) := by
  have step : Prim ``Nat.add [.tagged (2 ^ 62), .tagged (2 ^ 62)] operands
      (operands.allocate (HeapObject.initialMPZ (2 ^ 62 + 2 ^ 62))).1
      (operands.allocate (HeapObject.initialMPZ (2 ^ 62 + 2 ^ 62))).2 :=
    .natAdd (.inl ⟨by decide, rfl⟩) (.inl ⟨by decide, rfl⟩) (.natMPZ (by decide))
  have evaluation : EvalLet (model binaryPrims) operands natAddLet.type natAddLet.value
      (operands.allocate (HeapObject.initialMPZ (2 ^ 62 + 2 ^ 62))).1
      (operands.allocate (HeapObject.initialMPZ (2 ^ 62 + 2 ^ 62))).2 :=
    have aRead : (model binaryPrims).read operands ⟨`a⟩ = some (Value.tagged (2 ^ 62)) := by
      simp [model, operands, State.read_write]
    have bRead : (model binaryPrims).read operands ⟨`b⟩ = some (Value.tagged (2 ^ 62)) := by
      simp [model, operands, State.read_write]
    .fullApply (.cons (.fvar aRead) (.cons (.fvar bRead) .nil)) ⟨step, rfl⟩
  refine ⟨_, _, evaluation, LeafCovered.primLet (owned := []) (frame := []) (headroom := 1)
    rfl (fun _ _ _ _ step => .inl (binaryPrims_prim ``Nat.add _ _ _ _ step)) Nat.one_pos
    (fun _ h => by simp at h) operands_covered ?_ evaluation⟩
  intro _ _ lookup
  simp [operands, State.write_heap, State.empty, Heap.empty] at lookup

/-- The primitives whose calls are the steps of the table of the exported `Nat` runtime
functions. -/
def natTablePrims : Primitives :=
  { prims with call := NatCallOp.table.Call }

/-- `let y := Nat.gcd a b`. -/
def natGcdLet : LetDecl .impure :=
  { fvarId := ⟨`y⟩, binderName := `y, type := mkConst ``Nat,
    value := .fap ``Nat.gcd #[.fvar ⟨`a⟩, .fvar ⟨`b⟩] }

/-- `LeafCovered.primLet` at a call of the `Nat` table, `natGcdLet` from `operands`, with no
owned local and no frame: `Nat.gcd (2 ^ 62) (2 ^ 62)` is a tagged value, and `y` is
`LeafCovered` (one example). -/
theorem natGcd_primLet :
    ∃ finalState result,
      EvalLet (model natTablePrims) operands natGcdLet.type natGcdLet.value finalState result ∧
        LeafCovered (([⟨`y⟩] : List FVarId).filterMap (finalState.write ⟨`y⟩ result).read ++ [])
          (finalState.write ⟨`y⟩ result) := by
  have step : NatCallOp.table.Call ``Nat.gcd [.tagged (2 ^ 62), .tagged (2 ^ 62)] operands
      operands (.tagged (2 ^ 62)) :=
    ⟨.gcd, rfl, [2 ^ 62, 2 ^ 62],
      .cons (.inl ⟨by decide, rfl⟩) (.cons (.inl ⟨by decide, rfl⟩) .nil), trivial, by
        show LiteralEvaluation _ (.nat (Nat.gcd (2 ^ 62) (2 ^ 62))) _ _ _
        rw [Nat.gcd_self]
        exact .natImmediate (by decide)⟩
  have evaluation : EvalLet (model natTablePrims) operands natGcdLet.type natGcdLet.value
      operands (.tagged (2 ^ 62)) :=
    have aRead : (model natTablePrims).read operands ⟨`a⟩ = some (Value.tagged (2 ^ 62)) := by
      simp [model, operands, State.read_write]
    have bRead : (model natTablePrims).read operands ⟨`b⟩ = some (Value.tagged (2 ^ 62)) := by
      simp [model, operands, State.read_write]
    .fullApply (.cons (.fvar aRead) (.cons (.fvar bRead) .nil)) step
  refine ⟨_, _, evaluation, LeafCovered.primLet (owned := []) (frame := []) (headroom := 1)
    rfl (fun _ _ _ _ step => .inr step) Nat.one_pos (fun _ h => by simp at h) operands_covered ?_
    evaluation⟩
  intro _ _ lookup
  simp [operands, State.write_heap, State.empty, Heap.empty] at lookup

end CertiLeanTest.Heap.CoveredLeafLet

end

section

/-!
# Tests for the modeled externs on the covered fact with big-number leaves

Instances of the premises of `Source.Model.Prim.leafCovered`:

* `leafCovered_empty`: the empty state is `LeafCovered` with no tokens.
* `natAdd_big`: from every `LeafCovered` state, `Nat.add` of two tagged numbers whose sum is not
  small is a `Prim` step that allocates a big number; the state after it is not
  `State.CascadeHeap` (the heap condition of the covered fact), and it is `LeafCovered` with the
  result in front of the tokens (`Source.Model.Prim.leafCovered`, whose room premise holds since
  no argument is a heap value).
* `natAdd_big_empty`: its instance at the empty state.
* `natAdd_big_write`: `Source.Model.Prim.leafCovered_write` at that instance, with the result
  bound to an owned local.
* `move_tagged`: `LeafCovered.move` from a local `x` holding a tagged value to a local `y`.
-/
namespace CertiLeanTest.Heap.CoveredPrim

open CertiLean CertiLean.Runtime CertiLean.Source.Model

/-- The empty state is `LeafCovered` with no tokens. -/
theorem leafCovered_empty : LeafCovered [] State.empty :=
  ⟨⟨Source.Ownership.Invariant.Rel.refl _, fun _ _ h => by simp [State.empty, Heap.empty] at h,
      fun _ _ _ h => by simp [State.empty, Heap.empty] at h, fun _ h => by simp at h⟩,
    fun _ _ h => by simp [State.empty, Heap.empty] at h,
    fun _ _ h => by simp [State.empty, Heap.empty] at h⟩

/-- From every `LeafCovered` state, `Nat.add (2 ^ 62) (2 ^ 62)` on tagged arguments allocates a big
number: the state after it is not `State.CascadeHeap`, and it is `LeafCovered` with the result in
front of the tokens. -/
theorem natAdd_big {tokens : List Value} {s : State} (holds : LeafCovered tokens s) :
    ∃ s' r, Prim ``Nat.add [.tagged (2 ^ 62), .tagged (2 ^ 62)] s s' r ∧ ¬ s'.CascadeHeap ∧
      LeafCovered (r :: tokens) s' := by
  have step : Prim ``Nat.add [.tagged (2 ^ 62), .tagged (2 ^ 62)] s
      (s.allocate (HeapObject.initialMPZ (2 ^ 62 + 2 ^ 62))).1
      (s.allocate (HeapObject.initialMPZ (2 ^ 62 + 2 ^ 62))).2 :=
    .natAdd (.inl ⟨by decide, rfl⟩) (.inl ⟨by decide, rfl⟩) (.natMPZ (by decide))
  refine ⟨_, _, step, fun cascade => ?_, ?_⟩
  · rcases cascade s.next (HeapObject.initialMPZ (2 ^ 62 + 2 ^ 62)) (by simp [State.allocate]) with
      uncounted | ⟨_, _, _, _, _, payload⟩
    · simp [HeapObject.initialMPZ] at uncounted
    · simp [HeapObject.initialMPZ] at payload
  · rcases step.leafCovered holds (fun _ _ _ h => by simp at h) with done | ⟨_, h⟩
    · exact done
    · simp at h

/-- `natAdd_big` at the empty state. -/
theorem natAdd_big_empty :
    ∃ s' r, Prim ``Nat.add [.tagged (2 ^ 62), .tagged (2 ^ 62)] State.empty s' r ∧
      ¬ s'.CascadeHeap ∧ LeafCovered [r] s' :=
  natAdd_big leafCovered_empty

/-- `Source.Model.Prim.leafCovered_write` at `natAdd_big_empty`: binding the big sum to a local
`x` gives `LeafCovered` for the owned local `x`. -/
theorem natAdd_big_write :
    ∃ s' r, Prim ``Nat.add [.tagged (2 ^ 62), .tagged (2 ^ 62)] State.empty s' r ∧
      LeafCovered ((⟨`x⟩ :: ([] : List Lean.FVarId)).filterMap (s'.write ⟨`x⟩ r).read ++ [])
        (s'.write ⟨`x⟩ r) := by
  obtain ⟨s', r, step, -, -⟩ := natAdd_big_empty
  rcases step.leafCovered_write (frame := []) (owned := []) (resultId := ⟨`x⟩) leafCovered_empty
      (fun _ _ _ h => by simp at h) (fun _ h => by simp at h) with done | ⟨_, h⟩
  · exact ⟨s', r, step, done⟩
  · simp at h

/-- `LeafCovered.move` from a local `x` holding a tagged value to a new local `y`. -/
theorem move_tagged :
    LeafCovered (([⟨`y⟩] : List Lean.FVarId).filterMap
        ((State.empty.write ⟨`x⟩ (.tagged 0)).write ⟨`y⟩ (.tagged 0)).read ++ [])
      ((State.empty.write ⟨`x⟩ (.tagged 0)).write ⟨`y⟩ (.tagged 0)) := by
  have base : LeafCovered [.tagged 0] State.empty := leafCovered_empty.cons_persistent fun _ => nofun
  have values : ([⟨`x⟩] : List Lean.FVarId).filterMap (State.empty.write ⟨`x⟩ (.tagged 0)).read =
      [.tagged 0] := by
    simp [State.read_write]
  have holds : LeafCovered (([⟨`x⟩] : List Lean.FVarId).filterMap
      (State.empty.write ⟨`x⟩ (.tagged 0)).read ++ []) (State.empty.write ⟨`x⟩ (.tagged 0)) := by
    rw [values]
    exact ⟨base.1.write _ _, base.2.1.write _ _, base.2.2⟩
  exact holds.move (by simp [State.read_write]) (fun _ h => by simp at h)

end CertiLeanTest.Heap.CoveredPrim

end

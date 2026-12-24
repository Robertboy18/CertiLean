/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Ground.SourceCalls
import CertiLean.Tactic.Axioms
import CertiLean.Base.Kernel

/-!
# The reads of the pushes of an array need `GroundCallsIn`

`groundOf?_returns`, `groundAlloc?_returns` and `groundPushes?_returns` take `GroundCallsIn` for
the ground constants `refs`. With `GroundCalls` in its place each of the three claims is false
(`not_groundOfReturnsFromGroundCalls`, `not_groundAllocReturnsFromGroundCalls`,
`not_groundPushesReturnsFromGroundCalls`). The counterexample is one program, one model and one
run:

* `sharedPrims` is the source model with the `Array` calls and the calls `SharedCall` of the
  constant `shared` with no argument, which return an empty array object of their state and change
  nothing. `sharedRefs` gives `shared` the empty array, and `GroundCalls` holds for it
  (`sharedCalls`): the result of such a call is the empty array in its final heap.
* `sharedBody` is `let n := 1; let x := Array.mkEmpty ◾ n; let c := shared;
  let y := Array.push ◾ x c; return y`. `groundOf?` reads the array `[[]]` from it
  (`sharedBody_ground`).
* Its run from the empty state (`sharedBody_runs`) has `shared` return `x` itself, and the push
  writes `x` into `x` in place: the returned array contains itself, which is not the array `[[]]`
  in any heap where its address holds it (`not_sourceGround_self`).

`GroundCallsIn` fails for `sharedRefs` (`not_groundCallsIn_sharedRefs`): at the empty heap, the
result of a call must be an object that it allocated. So `GroundCallIn.groundCall` has no converse.
Each claim is stated as in the library, with `GroundCalls` for `GroundCallsIn` and, for
`groundAlloc?` and `groundPushes?`, a value that is `ground` in the final heap.

The two claims of `SourceCalls.lean` with the base premise `NameSteps` in place of `NameStepsIn`
are stated as `GroundCallsClosedCallFromNameSteps` (the claim of `groundCalls_closedCall`, with the
base conclusion `GroundCalls`) and `GroundTableReturnsFromNameSteps` (the claim of
`groundTable_returns`). Both are false (`not_groundCallsClosedCallFromNameSteps`,
`not_groundTableReturnsFromNameSteps`), by a second program, model and run:

* `aliasDecls` has three constants: `aliasArray` returns a new empty array, `aliasPrefix` the
  constructor `Alias.mk` of it (a name of hash `0` whose field is the empty array), and
  `aliasTop` has the body `let n := 1; let x := Array.mkEmpty ◾ n; let w := aliasPrefix;
  let t := "y"; let m := Name.str w t; let y := Array.push ◾ x m; return y`. `groundTable` reads
  the array of one name from `aliasTop` (`aliasTop_lookup`).
* `aliasPrim` is the source model with the `Array` calls and the calls `AliasName` of `Name.str`,
  which first copy the prefix with its field replaced by the array `x` under construction, empty
  like the field. It has `NameSteps` (`aliasNames`): the result is the name of the ground prefix in
  the final heap of the call.
* The run of `aliasTopBody` (`aliasTop_runs`) pushes the name on `x`, which the copy of the prefix
  reaches: the returned array is no array of a name whose prefix has the field `[]`
  (`not_sourceGround_alias`).

So the scope of the two library claims is `NameStepsIn`, which the calls of the functions that
build a `Name` in the source model have (`nameStepsIn_withNameCalls`).
-/

namespace CertiLeanTest.Program.GroundSharedPush

open Lean Lean.Compiler.LCNF
open CertiLean
open CertiLean.Runtime (Value Heap HeapObject)
open CertiLean.EmitC.ToClight

/-- A call of the constant `shared` with no argument that returns an empty array object of its
state and changes nothing. -/
def SharedCall (name : Name) (values : List Value) (state state' : Runtime.State)
    (result : Value) : Prop :=
  name = `shared ∧ values = [] ∧ state' = state ∧
    ∃ address object capacity, state.heap address = some object ∧
      object.payload = .array 0 capacity [] ∧ result = .heap address

/-- The source model with the `Array` calls and the calls of `SharedCall`. -/
def sharedPrims : Runtime.Primitives :=
  { Source.Model.prims.withArrayCalls with
    call := fun name values state state' result =>
      Source.Model.prims.withArrayCalls.call name values state state' result ∨
        SharedCall name values state state' result }

/-- The ground constants of the example: `shared` is the empty array. -/
def sharedRefs (name : Name) : Option GroundValue :=
  if name = `shared then some (.array []) else none

/-- `GroundCalls` holds for `sharedRefs` in `sharedPrims`: a call of `shared` returns an empty
array object of its state and changes nothing, and no function that builds a `Name` has a call. -/
theorem sharedCalls : GroundCalls (fun _ => none) sharedPrims sharedRefs := by
  intro name grounds ground found values state state' result fields call below
  cases grounds with
  | nil =>
      cases fields
      simp only [groundCall?, sharedRefs] at found
      split at found
      · rename_i named
        cases found
        subst named
        rcases call with call | ⟨-, -, rfl, address, object, capacity, lookup, payload_eq, rfl⟩
        · exact absurd call (Source.Model.not_call_withArrayCalls_prims (by decide) (by decide))
        · exact ⟨rfl, fun _ _ found => found, below,
            .array (elements := []) lookup payload_eq .nil⟩
      · cases found
  | cons =>
      rcases call with call | ⟨-, rfl, -⟩
      · exact absurd call (not_call_withArrayCalls_name (nameCall?_mem found))
      · cases fields

/-- The partial applications of `sharedPrims` are those of the source model: none. -/
theorem sharedPaps : GroundPaps (fun _ => none) sharedPrims.partialApply :=
  fun _ pap => pap.elim

/-- The `Array` calls of `sharedPrims` are their source steps. -/
theorem sharedArrays : ArraySteps sharedPrims.call := by
  intro op member values state state' result call
  rcases call with call | ⟨named, -⟩
  · exact arraySteps_withArrayCalls op member call
  · simp only [groundArrayOps, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> cases named

/-- `sharedPrims` has no call of `ByteArray.mk`. -/
theorem sharedBytes : ByteArrayMkSteps sharedPrims.call := by
  intro values state state' result call
  rcases call with call | ⟨named, -⟩
  · exact byteArrayMkSteps_withArrayCalls call
  · cases named

/-- The body `let n := 1; let x := Array.mkEmpty ◾ n; let c := shared; let y := Array.push ◾ x c;
return y`. -/
def sharedBody : Code .impure :=
  .let ⟨⟨`n⟩, `n, .const ``Nat [], .lit (.nat 1)⟩ <|
  .let ⟨⟨`x⟩, `x, .const ``Array [], .fap ``Array.mkEmpty #[.erased, .fvar ⟨`n⟩]⟩ <|
  .let ⟨⟨`c⟩, `c, .const ``Array [], .fap `shared #[]⟩ <|
  .let ⟨⟨`y⟩, `y, .const ``Array [], .fap ``Array.push #[.erased, .fvar ⟨`x⟩, .fvar ⟨`c⟩]⟩ <|
  .return ⟨`y⟩

/-- `groundOf?` reads the array `[[]]` from `sharedBody` with `sharedRefs`. -/
theorem sharedBody_ground :
    groundOf? (fun _ => none) sharedRefs [] sharedBody = some (.array [.array []]) := by
  kernel_rfl

/-- The state after `let n := 1`. -/
def sharedState₁ : Runtime.State := Runtime.State.empty.write ⟨`n⟩ (.tagged 1)

/-- The state after `let x := Array.mkEmpty ◾ n`: `x` is the empty array at the address `0`. -/
def sharedState₂ : Runtime.State :=
  (sharedState₁.allocate (Source.Model.arrayObject 1 [])).1.write ⟨`x⟩ (.heap 0)

/-- The final state of the run of `sharedBody`: the array at the address `0` holds itself. -/
def sharedFinal : Runtime.State :=
  ((sharedState₂.write ⟨`c⟩ (.heap 0)).replaceObject 0
    { Source.Model.arrayObject 1 [] with payload := .array 1 1 [.heap 0] }).write
    ⟨`y⟩ (.heap 0)

/-- The run of the rest of `sharedBody` after `let x := Array.mkEmpty ◾ n`, from
`sharedState₂`. -/
theorem sharedPushes_runs :
    Exec (Runtime.model sharedPrims) .empty sharedState₂
      (.let ⟨⟨`c⟩, `c, .const ``Array [], .fap `shared #[]⟩ <|
        .let ⟨⟨`y⟩, `y, .const ``Array [], .fap ``Array.push #[.erased, .fvar ⟨`x⟩, .fvar ⟨`c⟩]⟩ <|
        .return ⟨`y⟩)
      (.returned (.heap 0) sharedFinal) :=
  .letStep (.fullApply .nil (.inr ⟨rfl, rfl, rfl, 0, _, 1, rfl, rfl, rfl⟩)) <|
    .letStep (.fullApply (.cons .erased (.cons (.fvar rfl) (.cons (.fvar rfl) .nil)))
      (.inl (.inr ⟨.push, rfl, _, 0, _, _, 0, 1, [], rfl, rfl, rfl, rfl, by decide, trivial, rfl,
        rfl⟩))) <|
    .return rfl

/-- The run of `sharedBody` from the empty state returns the address `0` in `sharedFinal`. -/
theorem sharedBody_runs :
    Exec (Runtime.model sharedPrims) .empty Runtime.State.empty sharedBody
      (.returned (.heap 0) sharedFinal) :=
  .letStep (.literal (Runtime.LiteralEvaluation.natImmediate (by decide))) <|
    .letStep (.fullApply (.cons .erased (.cons (.fvar rfl) .nil))
      (.inl (.inr ⟨.mkEmpty, rfl, _, 1, rfl, show 24 + 8 * 1 < 2 ^ 64 by decide, rfl⟩)))
      sharedPushes_runs

/-- An array object at the address `0` whose one element is the address `0` is not the array
`[[]]`. -/
theorem not_sourceGround_self {functions : Name → Option (String × Nat)} {heap : Heap}
    {object : HeapObject} (lookup : heap 0 = some object)
    (payload_eq : object.payload = .array 1 1 [.heap 0]) :
    ¬ SourceGround functions heap (.heap 0) (.array [.array []]) := by
  intro ground
  cases ground with
  | array lookup' payload' fields =>
      rw [lookup] at lookup'
      cases lookup'
      rw [payload_eq] at payload'
      injection payload' with _ _ elements_eq
      subst elements_eq
      cases fields with
      | cons head _ =>
          cases head with
          | array lookup'' payload'' fields' =>
              rw [lookup] at lookup''
              cases lookup''
              rw [payload_eq] at payload''
              injection payload'' with _ _ elements_eq
              subst elements_eq
              cases fields'

/-- The address `0` of `sharedFinal` holds the array whose one element is the address `0`. -/
theorem sharedFinal_lookup :
    sharedFinal.heap 0 =
      some { Source.Model.arrayObject 1 [] with payload := .array 1 1 [.heap 0] } :=
  rfl

/-- The claim of `groundOf?_returns` with `GroundCalls` for `refs` in place of `GroundCallsIn`. -/
def GroundOfReturnsFromGroundCalls : Prop :=
  ∀ (primitives : Runtime.Primitives) (functions : Name → Option (String × Nat)),
    Runtime.LiteralRefinement primitives RuntimeLimits.lean64 →
    Runtime.BoxingRefinement primitives → primitives.byteOrder = .little →
    ∀ (refs : Name → Option GroundValue), GroundCalls functions primitives refs →
    GroundPaps functions primitives.partialApply → ArraySteps primitives.call →
    ByteArrayMkSteps primitives.call →
    ∀ (joins : JoinEnv) (state : (Runtime.model primitives).State) (code : Code .impure)
      (outcome : ExecResult (Runtime.model primitives)),
      Exec (Runtime.model primitives) joins state code outcome →
      ∀ (locals : List (FVarId × GroundLocal)) (ground : GroundValue),
        state.HeapBelowNext → LocalsHold functions state.heap locals state →
          groundOf? functions refs locals code = some ground →
        ∃ (value : Value) (final : Runtime.State),
          outcome = .returned value final ∧ SourceGround functions final.heap value ground ∧
            (∀ address object, state.heap address = some object →
              final.heap address = some object) ∧ final.HeapBelowNext

/-- **`groundOf?_returns` needs `GroundCallsIn`.** Its claim with `GroundCalls` for `refs` is false:
at `sharedPrims`, `sharedRefs` and the run of `sharedBody` from the empty state, the returned array
contains itself. -/
theorem not_groundOfReturnsFromGroundCalls : ¬ GroundOfReturnsFromGroundCalls := by
  intro claim
  obtain ⟨value, final, outcome_eq, ground, -, -⟩ :=
    claim sharedPrims (fun _ => none) (fun _ _ _ _ evaluation => evaluation)
      ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩ rfl
      sharedRefs sharedCalls sharedPaps sharedArrays sharedBytes .empty Runtime.State.empty
      sharedBody _ sharedBody_runs [] _ (fun _ _ found => by cases found) (LocalsHold.nil _)
      sharedBody_ground
  cases outcome_eq
  exact not_sourceGround_self sharedFinal_lookup rfl ground

/-- The heap of `sharedState₁` lies below its next address: it has no object. -/
theorem sharedState₁_below : sharedState₁.HeapBelowNext :=
  fun _ _ found => by cases found

/-- `GroundCallsIn` fails for `sharedRefs` in `sharedPrims`: at the empty heap, the call of
`shared` that returns the empty array of its state returns no object of the empty heap or of
those it allocated. So `GroundCallIn.groundCall` has no converse. -/
theorem not_groundCallsIn_sharedRefs : ¬ GroundCallsIn (fun _ => none) sharedPrims sharedRefs := by
  intro calls
  obtain ⟨-, -, -, source⟩ :=
    calls (name := `shared) (grounds := []) (ground := .array []) rfl
      (heap := Runtime.Heap.empty)
      (state := (sharedState₁.allocate (Source.Model.arrayObject 1 [])).1)
      (fun _ _ found => by cases found) .nil (.inr ⟨rfl, rfl, rfl, 0, _, 1, rfl, rfl, rfl⟩)
      (sharedState₁.allocate_heapBelowNext _ sharedState₁_below)
  cases source with
  | array lookup _ _ => cases lookup

/-- The claim of `groundAlloc?_returns` with `GroundCalls` for `refs` in place of `GroundCallsIn`,
for a value that is `ground` in the final heap. -/
def GroundAllocReturnsFromGroundCalls : Prop :=
  ∀ (primitives : Runtime.Primitives) (functions : Name → Option (String × Nat)),
    Runtime.LiteralRefinement primitives RuntimeLimits.lean64 →
    Runtime.BoxingRefinement primitives → primitives.byteOrder = .little →
    ∀ (refs : Name → Option GroundValue), GroundCalls functions primitives refs →
    GroundPaps functions primitives.partialApply → ArraySteps primitives.call →
    ByteArrayMkSteps primitives.call →
    ∀ (locals : List (FVarId × GroundLocal)) (state state' : Runtime.State)
      (declaration : LetDecl .impure) (next : Code .impure) (result : Value) (joins : JoinEnv)
      (outcome : ExecResult (Runtime.model primitives)) (ground : GroundValue),
      EvalLet (Runtime.model primitives) state declaration.type declaration.value state' result →
      Exec (Runtime.model primitives) joins
        ((Runtime.model primitives).write state' declaration.fvarId result) next outcome →
      state.HeapBelowNext → LocalsHold functions state.heap locals state →
      groundAlloc? functions refs locals declaration next = some ground →
      ∃ (value : Value) (final : Runtime.State),
        outcome = .returned value final ∧ SourceGround functions final.heap value ground ∧
          (∀ address object, state.heap address = some object →
            final.heap address = some object) ∧ final.HeapBelowNext

/-- **`groundAlloc?_returns` needs `GroundCallsIn`.** Its claim with `GroundCalls` for `refs` is
false: at `let x := Array.mkEmpty ◾ n` from `sharedState₁`, followed by the run of the rest of
`sharedBody`. -/
theorem not_groundAllocReturnsFromGroundCalls : ¬ GroundAllocReturnsFromGroundCalls := by
  intro claim
  obtain ⟨value, final, outcome_eq, ground, -, -⟩ :=
    claim sharedPrims (fun _ => none) (fun _ _ _ _ evaluation => evaluation)
      ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩ rfl
      sharedRefs sharedCalls sharedPaps sharedArrays sharedBytes [] sharedState₁ _
      ⟨⟨`x⟩, `x, .const ``Array [], .fap ``Array.mkEmpty #[.erased, .fvar ⟨`n⟩]⟩ _ _ .empty _
      (.array [.array []])
      (.fullApply (.cons .erased (.cons (.fvar rfl) .nil))
        (.inl (.inr ⟨.mkEmpty, rfl, _, 1, rfl, show 24 + 8 * 1 < 2 ^ 64 by decide, rfl⟩)))
      sharedPushes_runs sharedState₁_below (LocalsHold.nil _) (by kernel_rfl)
  cases outcome_eq
  exact not_sourceGround_self sharedFinal_lookup rfl ground

/-- The claim of `groundPushes?_returns` with `GroundCalls` for `refs` in place of `GroundCallsIn`,
for a value that is `ground` in the final heap, from a state whose locals hold in a heap `heap`
whose objects the state has. -/
def GroundPushesReturnsFromGroundCalls : Prop :=
  ∀ (primitives : Runtime.Primitives) (functions : Name → Option (String × Nat)),
    Runtime.LiteralRefinement primitives RuntimeLimits.lean64 →
    Runtime.BoxingRefinement primitives → primitives.byteOrder = .little →
    ∀ (refs : Name → Option GroundValue), GroundCalls functions primitives refs →
    GroundPaps functions primitives.partialApply → ArraySteps primitives.call →
    ByteArrayMkSteps primitives.call →
    ∀ (heap : Heap) (address : Runtime.Address), heap address = none →
    ∀ (joins : JoinEnv) (state : Runtime.State) (code : Code .impure)
      (outcome : ExecResult (Runtime.model primitives)),
      Exec (Runtime.model primitives) joins state code outcome →
    ∀ (locals : List (FVarId × GroundLocal)) (id : FVarId) (reversed : List GroundValue)
      (object : HeapObject) (capacity : Nat) (elements : List Value) (ground : GroundValue),
      LocalsHold functions heap locals state → state.read id = some (.heap address) →
      (∀ other found, heap other = some found → state.heap other = some found) →
      state.HeapBelowNext → state.heap address = some object →
      object.payload = .array elements.length capacity elements →
      SourceFields functions heap elements reversed.reverse →
      groundPushes? functions refs locals id reversed code = some ground →
      ∃ (value : Value) (final : Runtime.State),
        outcome = .returned value final ∧ SourceGround functions final.heap value ground ∧
          (∀ other found, heap other = some found → final.heap other = some found) ∧
          final.HeapBelowNext

/-- **`groundPushes?_returns` needs `GroundCallsIn`.** Its claim with `GroundCalls` for `refs` is
false: at the empty array `x` of `sharedState₂` and the run of the rest of `sharedBody`. -/
theorem not_groundPushesReturnsFromGroundCalls : ¬ GroundPushesReturnsFromGroundCalls := by
  intro claim
  obtain ⟨value, final, outcome_eq, ground, -, -⟩ :=
    claim sharedPrims (fun _ => none) (fun _ _ _ _ evaluation => evaluation)
      ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩ rfl
      sharedRefs sharedCalls sharedPaps sharedArrays sharedBytes Runtime.Heap.empty 0 rfl .empty
      sharedState₂ _ _ sharedPushes_runs [] ⟨`x⟩ [] _ 1 [] (.array [.array []])
      (LocalsHold.nil _) rfl
      (fun _ _ found => by cases found)
      (sharedState₁.allocate_heapBelowNext _ sharedState₁_below) rfl rfl .nil
      (by kernel_rfl)
  cases outcome_eq
  exact not_sourceGround_self sharedFinal_lookup rfl ground

/-- The claim of `groundCalls_closedCall` with `NameSteps` for `NameStepsIn` and the conclusion
`GroundCalls` for `GroundCallsIn`. False (`not_groundCallsClosedCallFromNameSteps`): a call that
builds a `Name` may return an object that reaches an array under construction. -/
def GroundCallsClosedCallFromNameSteps : Prop :=
  ∀ (primitives : Runtime.Primitives) (functions : Name → Option (String × Nat))
    (P : List (Decl .impure)) (prim : Source.CallRel (Runtime.model primitives)),
    Runtime.LiteralRefinement primitives RuntimeLimits.lean64 →
    Runtime.BoxingRefinement primitives → primitives.byteOrder = .little →
    (P.map (·.name)).Nodup →
    (∀ name ground, (groundTable P functions).lookup name = some ground →
      ∀ state state' result, ¬ prim name [] state state' result) →
    GroundPaps functions primitives.partialApply → ArraySteps prim → ByteArrayMkSteps prim →
    NameSteps functions prim →
    (∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      declaration.name ∉ groundArrayNames) →
    (∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      declaration.name ∉ nameOpNames) →
    GroundCalls functions
      { primitives with
        call := Source.closedCall (rt := Runtime.model primitives) P prim
          Source.Model.enter Source.Model.leave }
      fun name => (groundTable P functions).lookup name

/-- The claim of `groundTable_returns` with `NameSteps` for `NameStepsIn`. False
(`not_groundTableReturnsFromNameSteps`). -/
def GroundTableReturnsFromNameSteps : Prop :=
  ∀ (primitives : Runtime.Primitives) (functions : Name → Option (String × Nat))
    (P : List (Decl .impure)) (prim : Source.CallRel (Runtime.model primitives)),
    Runtime.LiteralRefinement primitives RuntimeLimits.lean64 →
    Runtime.BoxingRefinement primitives → primitives.byteOrder = .little →
    (P.map (·.name)).Nodup →
    (∀ name ground, (groundTable P functions).lookup name = some ground →
      ∀ state state' result, ¬ prim name [] state state' result) →
    GroundPaps functions primitives.partialApply → ArraySteps prim → ByteArrayMkSteps prim →
    NameSteps functions prim →
    (∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      declaration.name ∉ groundArrayNames) →
    (∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      declaration.name ∉ nameOpNames) →
    ∀ (declaration : Decl .impure), declaration ∈ P → ∀ (body : Code .impure),
      declaration.value = .code body → ∀ (ground : GroundValue),
      (groundTable P functions).lookup declaration.name = some ground →
    ∀ (joins : JoinEnv) (state : Runtime.State)
      (outcome : ExecResult (Runtime.model
        { primitives with
          call := Source.closedCall (rt := Runtime.model primitives) P prim
            Source.Model.enter Source.Model.leave })),
      Exec (Runtime.model
        { primitives with
          call := Source.closedCall (rt := Runtime.model primitives) P prim
            Source.Model.enter Source.Model.leave }) joins state body outcome →
      state.HeapBelowNext →
      ∃ (value : Value) (final : Runtime.State),
        outcome = .returned value final ∧ SourceGround functions final.heap value ground ∧
          (∀ address object, state.heap address = some object →
            final.heap address = some object) ∧ final.HeapBelowNext

/-- `GroundCallsClosedCallFromNameSteps` with `NameStepsIn` for `NameSteps` holds: it is
`groundCalls_closedCall` followed by `GroundCallIn.groundCall`. -/
example : ∀ (primitives : Runtime.Primitives) (functions : Name → Option (String × Nat))
    (P : List (Decl .impure)) (prim : Source.CallRel (Runtime.model primitives)),
    Runtime.LiteralRefinement primitives RuntimeLimits.lean64 →
    Runtime.BoxingRefinement primitives → primitives.byteOrder = .little →
    (P.map (·.name)).Nodup →
    (∀ name ground, (groundTable P functions).lookup name = some ground →
      ∀ state state' result, ¬ prim name [] state state' result) →
    GroundPaps functions primitives.partialApply → ArraySteps prim → ByteArrayMkSteps prim →
    NameStepsIn functions prim →
    (∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      declaration.name ∉ groundArrayNames) →
    (∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      declaration.name ∉ nameOpNames) →
    GroundCalls functions
      { primitives with
        call := Source.closedCall (rt := Runtime.model primitives) P prim
          Source.Model.enter Source.Model.leave }
      fun name => (groundTable P functions).lookup name :=
  fun _ _ _ _ literal boxing byteOrder_eq namesNodup noPrim paps arrays bytes names notArray
      notName _ _ _ found =>
    GroundCallIn.groundCall
      (groundCalls_closedCall literal boxing byteOrder_eq namesNodup noPrim paps arrays bytes
        names notArray notName found)

/-! ## The two claims with `NameSteps` are false

`NameSteps` asks of a call that builds a `Name` only that its result is ground in its final heap.
Such a call may copy its prefix with an array field replaced by another empty array of its heap,
the array that its caller builds: while that array is empty the copy is the same ground prefix.
The caller then pushes the name on that array, which the name reaches: the array is no longer the
ground value that the reader reads. `NameStepsIn` rules the copy out, since at the empty heap its
field is no object of the call. -/

/-- The constructor of the prefix of the counterexample: the tag `1`, one object field and eight
scalar bytes, so that its value is a name whose hash is `0`. -/
def aliasInfo : CtorInfo := { name := `Alias.mk, cidx := 1, size := 1, usize := 0, ssize := 8 }

/-- The body `let n := 1; let x := Array.mkEmpty ◾ n; return x`. -/
def aliasArrayBody : Code .impure :=
  .let ⟨⟨`n⟩, `n, .const ``Nat [], .lit (.nat 1)⟩ <|
  .let ⟨⟨`x⟩, `x, .const ``Array [], .fap ``Array.mkEmpty #[.erased, .fvar ⟨`n⟩]⟩ <|
  .return ⟨`x⟩

/-- The body `let a := aliasArray; let c := Alias.mk a; return c`. -/
def aliasPrefixBody : Code .impure :=
  .let ⟨⟨`a⟩, `a, .const ``Array [], .fap `aliasArray #[]⟩ <|
  .let ⟨⟨`c⟩, `c, .const ``Name [], .ctor aliasInfo #[.fvar ⟨`a⟩]⟩ <|
  .return ⟨`c⟩

/-- The body `let n := 1; let x := Array.mkEmpty ◾ n; let w := aliasPrefix; let t := "y";
let m := Name.str w t; let y := Array.push ◾ x m; return y`. -/
def aliasTopBody : Code .impure :=
  .let ⟨⟨`n⟩, `n, .const ``Nat [], .lit (.nat 1)⟩ <|
  .let ⟨⟨`x⟩, `x, .const ``Array [], .fap ``Array.mkEmpty #[.erased, .fvar ⟨`n⟩]⟩ <|
  .let ⟨⟨`w⟩, `w, .const ``Name [], .fap `aliasPrefix #[]⟩ <|
  .let ⟨⟨`t⟩, `t, .const ``String [], .lit (.str "y")⟩ <|
  .let ⟨⟨`m⟩, `m, .const ``Name [], .fap strOverride #[.fvar ⟨`w⟩, .fvar ⟨`t⟩]⟩ <|
  .let ⟨⟨`y⟩, `y, .const ``Array [], .fap ``Array.push #[.erased, .fvar ⟨`x⟩, .fvar ⟨`m⟩]⟩ <|
  .return ⟨`y⟩

/-- The declaration without parameter of the name `name` and the body `body`. -/
def aliasDecl (name : Name) (body : Code .impure) : Decl .impure where
  name := name
  levelParams := []
  type := default
  params := #[]
  value := .code body
  inlineAttr? := none

/-- The program of the counterexample: `aliasArray`, `aliasPrefix` and `aliasTop`. -/
def aliasDecls : List (Decl .impure) :=
  [aliasDecl `aliasArray aliasArrayBody, aliasDecl `aliasPrefix aliasPrefixBody,
    aliasDecl `aliasTop aliasTopBody]

/-- The ground value that `groundTable` reads from `aliasTop`: the array of the name
`Name.str (Alias.mk #[]) "y"`. -/
def aliasTopGround : GroundValue :=
  .array [.constructor 1 [.constructor 1 [.array []] [0], .string "y"]
    (hashWords (mixHash64 0 (stringHash "y")))]

/-- `groundTable` reads `aliasTopGround` from `aliasTop`. -/
theorem aliasTop_lookup :
    groundCall? (fun name => (groundTable aliasDecls (fun _ => none)).lookup name) `aliasTop [] =
      some aliasTopGround := by
  kernel_rfl

/-- A call of `Name.str` on the prefix at the address `2` and the string at the address `3`, when
the addresses `0` and `1` hold empty arrays and the address `2` the constructor of `aliasInfo` whose
field is the address `1`: it allocates a copy of the prefix whose field is the address `0`, then
does the `Name.str` step on that copy. -/
def AliasName (name : Name) (values : List Value) (state state' : Runtime.State)
    (result : Value) : Prop :=
  name = strOverride ∧ values = [.heap 2, .heap 3] ∧
    state.heap 0 = some (Source.Model.arrayObject 1 []) ∧
    state.heap 1 = some (Source.Model.arrayObject 1 []) ∧
    state.heap 2 = some (HeapObject.initialConstructor aliasInfo [.heap 1]) ∧
    NameStrStep (.heap state.next) (.heap 3)
      (state.allocate (HeapObject.initialConstructor aliasInfo [.heap 0])).1 state' result

/-- The calls of the source model with the `Array` calls and the calls of `AliasName`. -/
def aliasPrim (name : Name) (values : List Value) (state state' : Runtime.State)
    (result : Value) : Prop :=
  Source.Model.prims.withArrayCalls.call name values state state' result ∨
    AliasName name values state state' result

/-- The model of the counterexample: the closed calls of `aliasDecls` over `aliasPrim`. -/
def aliasModel : Runtime.Primitives :=
  { Source.Model.prims.withArrayCalls with
    call := Source.closedCall (rt := Runtime.model Source.Model.prims.withArrayCalls) aliasDecls
      aliasPrim Source.Model.enter Source.Model.leave }

/-- A value that is `ground` at an address of a heap is `ground` at every address with the same
object. -/
theorem sourceGround_heap_eq {functions : Name → Option (String × Nat)} {heap : Heap}
    {address address' : Runtime.Address} {ground : GroundValue}
    (same : heap address' = heap address)
    (source : SourceGround functions heap (.heap address) ground) :
    SourceGround functions heap (.heap address') ground := by
  cases source with
  | string data lookup payload_eq => exact .string data (same.trans lookup) payload_eq
  | constructor lookup tag_eq payload_eq fieldsGround =>
      exact .constructor (same.trans lookup) tag_eq payload_eq fieldsGround
  | array lookup payload_eq elementsGround =>
      exact .array (same.trans lookup) payload_eq elementsGround
  | closure lookup function_eq payload_eq fixedGround =>
      exact .closure (same.trans lookup) function_eq payload_eq fixedGround
  | byteArray lookup payload_eq => exact .byteArray (same.trans lookup) payload_eq

/-- Two values that are ground values are two ground values. -/
theorem sourceFields_pair {functions : Name → Option (String × Nat)} {heap : Heap}
    {first second : Value} {grounds : List GroundValue}
    (fields : SourceFields functions heap [first, second] grounds) :
    ∃ ground ground', grounds = [ground, ground'] ∧ SourceGround functions heap first ground ∧
      SourceGround functions heap second ground' := by
  cases fields with
  | cons head tail =>
      cases tail with
      | cons head' tail' =>
          cases tail'
          exact ⟨_, _, rfl, head, head'⟩

/-- `aliasPrim` has `NameSteps`: a call of `AliasName` on a prefix and a string that are ground
values returns a value that is the name of them in its final heap, since the copy of the prefix is
the same ground value as long as the address `0` holds the same empty array as the address `1`. -/
theorem aliasNames : NameSteps (fun _ => none) aliasPrim := by
  intro name grounds ground found values state state' result fields call below
  rcases call with call | ⟨rfl, rfl, zero, one, two, step⟩
  · exact absurd call (not_call_withArrayCalls_name (nameCall?_mem found))
  obtain ⟨preGround, strGround, rfl, preSource, strSource⟩ := sourceFields_pair fields
  unfold nameCall? at found
  rw [ite_eq_left rfl] at found
  cases strGround with
  | string text =>
      have grows := allocate_grows below (HeapObject.initialConstructor aliasInfo [.heap 0])
      have copied : SourceGround (fun _ => none)
          (state.allocate (HeapObject.initialConstructor aliasInfo [.heap 0])).1.heap
          (.heap state.next) preGround := by
        cases preSource with
        | constructor lookup tag_eq payload_eq fieldsGround =>
            rw [two] at lookup
            cases lookup
            injection payload_eq with fields_eq usizes_eq bytes_eq
            subst fields_eq usizes_eq bytes_eq
            cases fieldsGround with
            | cons fieldSource rest =>
                cases rest
                exact .constructor (Runtime.State.allocate_lookup _ _) tag_eq rfl
                  (.cons ((sourceGround_heap_eq (zero.trans one.symm) fieldSource).mono grows)
                    .nil)
        | string _ lookup payload_eq =>
            rw [two] at lookup
            cases lookup
            cases payload_eq
        | array lookup payload_eq _ =>
            rw [two] at lookup
            cases lookup
            cases payload_eq
        | closure lookup _ payload_eq _ =>
            rw [two] at lookup
            cases lookup
            cases payload_eq
        | byteArray lookup payload_eq =>
            rw [two] at lookup
            cases lookup
            cases payload_eq
      obtain ⟨locals_eq, grows', below', source⟩ :=
        nameStrStep_ground (Runtime.State.allocate_heapBelowNext _ _ below) copied
          (strSource.mono grows) found step
      exact ⟨locals_eq, fun address object lookup => grows' _ _ (grows _ _ lookup), below', source⟩
  | _ => cases found

/-- The `Array` calls of `aliasPrim` are their source steps. -/
theorem aliasArrays : ArraySteps aliasPrim := by
  intro op member values state state' result call
  rcases call with call | ⟨named, -⟩
  · exact arraySteps_withArrayCalls op member call
  · simp only [groundArrayOps, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> cases named

/-- `aliasPrim` has no call of `ByteArray.mk`. -/
theorem aliasBytes : ByteArrayMkSteps aliasPrim := by
  intro values state state' result call
  rcases call with call | ⟨named, -⟩
  · exact byteArrayMkSteps_withArrayCalls call
  · cases named

/-- The names of `aliasDecls` are distinct. -/
theorem aliasNodup : (aliasDecls.map (·.name)).Nodup := by decide

/-- `aliasPrim` has no call without argument of a constant of `groundTable aliasDecls`. -/
theorem aliasNoPrim : ∀ name ground,
    (groundTable aliasDecls (fun _ => none)).lookup name = some ground →
      ∀ state state' result, ¬ aliasPrim name [] state state' result := by
  intro name ground found state state' result call
  obtain ⟨declaration, member, rfl, -⟩ := groundTable_lookup aliasNodup found
  rcases call with call | ⟨-, values_eq, -⟩
  · simp only [aliasDecls, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;>
      exact Source.Model.not_call_withArrayCalls_prims (by decide) (by decide) call
  · cases values_eq

/-- No declaration of `aliasDecls` is named after an `Array` extern or `ByteArray.mk`. -/
theorem aliasNotArray : ∀ declaration ∈ aliasDecls, ∀ body, declaration.value = .code body →
    declaration.name ∉ groundArrayNames := by
  intro declaration member _ _
  simp only [aliasDecls, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> decide

/-- No declaration of `aliasDecls` is named after a function that builds a `Name`. -/
theorem aliasNotName : ∀ declaration ∈ aliasDecls, ∀ body, declaration.value = .code body →
    declaration.name ∉ nameOpNames := by
  intro declaration member _ _
  simp only [aliasDecls, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> decide

/-- The address `0` holds an array whose one element is the address `5`, the address `5` a
constructor whose first field is the address `4`, and the address `4` a constructor whose one field
is the address `0`. -/
def AliasCycle (heap : Heap) : Prop :=
  (∃ object, heap 0 = some object ∧ object.payload = .array 1 1 [.heap 5]) ∧
    (∃ object usizes bytes, heap 5 = some object ∧
      object.payload = .constructor [.heap 4, .heap 3] usizes bytes) ∧
    ∃ object usizes bytes, heap 4 = some object ∧
      object.payload = .constructor [.heap 0] usizes bytes

/-- The elements of an array object that is a ground array are its ground elements. -/
theorem elements_of_array {functions : Name → Option (String × Nat)} {heap : Heap}
    {address : Runtime.Address} {object : HeapObject} {length capacity : Nat}
    {elements : List Value} {grounds : List GroundValue} (lookup : heap address = some object)
    (payload_eq : object.payload = .array length capacity elements)
    (source : SourceGround functions heap (.heap address) (.array grounds)) :
    SourceFields functions heap elements grounds := by
  cases source with
  | array lookup' payload' elementsGround =>
      rw [lookup] at lookup'
      cases lookup'
      rw [payload_eq] at payload'
      injection payload' with _ _ elements_eq
      subst elements_eq
      exact elementsGround

/-- The fields of a constructor object that is a ground constructor are its ground fields. -/
theorem fields_of_constructor {functions : Name → Option (String × Nat)} {heap : Heap}
    {address : Runtime.Address} {object : HeapObject} {fields : List Value}
    {usizes : List UInt64} {bytes : List UInt8} {tag : Nat} {objects : List GroundValue}
    {words : List Nat} (lookup : heap address = some object)
    (payload_eq : object.payload = .constructor fields usizes bytes)
    (source : SourceGround functions heap (.heap address) (.constructor tag objects words)) :
    SourceFields functions heap fields objects := by
  cases source with
  | constructor lookup' _ payload' fieldsGround =>
      rw [lookup] at lookup'
      cases lookup'
      rw [payload_eq] at payload'
      injection payload' with fields_eq
      subst fields_eq
      exact fieldsGround

/-- In a heap of `AliasCycle`, the address `0` is no array of a name whose prefix has the field
`[]`: that field is the address `0` itself, whose array has one element. -/
theorem not_sourceGround_alias {functions : Name → Option (String × Nat)} {heap : Heap}
    (cycle : AliasCycle heap) {tag tag' : Nat} {words words' : List Nat} {text : GroundValue} :
    ¬ SourceGround functions heap (.heap 0)
      (.array [.constructor tag [.constructor tag' [.array []] words', text] words]) := by
  intro source
  obtain ⟨⟨_, zero, zero_eq⟩, ⟨_, _, _, five, five_eq⟩, ⟨_, _, _, four, four_eq⟩⟩ := cycle
  cases elements_of_array zero zero_eq source with
  | cons nameSource _ =>
      cases fields_of_constructor five five_eq nameSource with
      | cons prefixSource _ =>
          cases fields_of_constructor four four_eq prefixSource with
          | cons arraySource _ => cases elements_of_array zero zero_eq arraySource

/-- The run of `aliasTopBody` from the entry state of a call from the empty state returns the
address `0` in a heap of `AliasCycle`: the call of `aliasPrefix` allocates the empty array `1` and
the constructor `2` on it, the string `"y"` is at `3`, the call of `Name.str` allocates the copy
`4` of `2` on `0` and the name `5`, and the push writes `5` into `0` in place. -/
theorem aliasTop_runs :
    ∃ final, Exec (Runtime.model aliasModel) .empty (Source.Model.enter Runtime.State.empty)
      aliasTopBody (.returned (.heap 0) final) ∧ AliasCycle final.heap := by
  refine ⟨_,
    .letStep (.literal (Runtime.LiteralEvaluation.natImmediate (by decide))) <|
    .letStep (.fullApply (.cons .erased (.cons (.fvar rfl) .nil))
      (Source.closedCall_prim (.inl (.inr
        ⟨.mkEmpty, rfl, _, 1, rfl, show 24 + 8 * 1 < 2 ^ 64 by decide, rfl⟩)))) <|
    .letStep (.fullApply .nil
      (Source.closedCall_body (d := aliasDecl `aliasPrefix aliasPrefixBody)
        (by simp [aliasDecls]) rfl rfl
        (.letStep (.fullApply .nil
          (Source.closedCall_body (d := aliasDecl `aliasArray aliasArrayBody)
            (by simp [aliasDecls]) rfl rfl
            (.letStep (.literal (Runtime.LiteralEvaluation.natImmediate (by decide))) <|
              .letStep (.fullApply (.cons .erased (.cons (.fvar rfl) .nil))
                (Source.closedCall_prim (.inl (.inr
                  ⟨.mkEmpty, rfl, _, 1, rfl, show 24 + 8 * 1 < 2 ^ 64 by decide, rfl⟩)))) <|
              .return rfl))) <|
          .letStep (.constructor (.cons (.fvar rfl) .nil) rfl) <|
          .return rfl))) <|
    .letStep (.literal (Runtime.LiteralEvaluation.string (limits := RuntimeLimits.lean64))) <|
    .letStep (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
      (Source.closedCall_prim (.inr ⟨rfl, rfl, rfl, rfl, rfl, 0, "y", 3, _, rfl, rfl, rfl, rfl,
        rfl⟩))) <|
    .letStep (.fullApply (.cons .erased (.cons (.fvar rfl) (.cons (.fvar rfl) .nil)))
      (Source.closedCall_prim (.inl (.inr
        ⟨.push, rfl, _, 0, _, _, 0, 1, [], rfl, rfl, rfl, rfl, by decide, trivial, rfl, rfl⟩)))) <|
    .return rfl, ?_⟩
  exact ⟨⟨_, rfl, rfl⟩, ⟨_, _, _, rfl, rfl⟩, ⟨_, _, _, rfl, rfl⟩⟩

/-- **`groundCalls_closedCall` needs `NameStepsIn`.** `GroundCallsClosedCallFromNameSteps` is false:
at `aliasDecls` over `aliasPrim`, which has `NameSteps` (`aliasNames`), the closed call of
`aliasTop` from the empty state returns an array that contains a name that reaches the array. -/
theorem not_groundCallsClosedCallFromNameSteps : ¬ GroundCallsClosedCallFromNameSteps := by
  intro claim
  obtain ⟨final, run, cycle⟩ := aliasTop_runs
  have run' : Exec (Source.withCall (Runtime.model Source.Model.prims.withArrayCalls)
      (Source.closedCall aliasDecls aliasPrim Source.Model.enter Source.Model.leave)) .empty
      (Source.Model.enter Runtime.State.empty) aliasTopBody (.returned (.heap 0) final) := run
  obtain ⟨-, -, -, source⟩ :=
    claim Source.Model.prims.withArrayCalls (fun _ => none) aliasDecls aliasPrim
      (fun _ _ _ _ evaluation => evaluation)
      ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩ rfl
      aliasNodup aliasNoPrim (fun _ pap => pap.elim) aliasArrays aliasBytes aliasNames
      aliasNotArray aliasNotName aliasTop_lookup .nil
      (Source.closedCall_body (d := aliasDecl `aliasTop aliasTopBody) (s := Runtime.State.empty)
        (by simp [aliasDecls]) rfl rfl run')
      (fun _ _ found => by cases found)
  exact not_sourceGround_alias cycle source

/-- **`groundTable_returns` needs `NameStepsIn`.** `GroundTableReturnsFromNameSteps` is false: at
`aliasDecls` over `aliasPrim`, which has `NameSteps` (`aliasNames`), the run of the body of
`aliasTop` returns an array that contains a name that reaches the array. -/
theorem not_groundTableReturnsFromNameSteps : ¬ GroundTableReturnsFromNameSteps := by
  intro claim
  obtain ⟨final, run, cycle⟩ := aliasTop_runs
  obtain ⟨value, final', outcome_eq, source, -, -⟩ :=
    claim Source.Model.prims.withArrayCalls (fun _ => none) aliasDecls aliasPrim
      (fun _ _ _ _ evaluation => evaluation)
      ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩ rfl
      aliasNodup aliasNoPrim (fun _ pap => pap.elim) aliasArrays aliasBytes aliasNames
      aliasNotArray aliasNotName (aliasDecl `aliasTop aliasTopBody) (by simp [aliasDecls]) _ rfl
      aliasTopGround aliasTop_lookup .empty _ _ run (fun _ _ found => by cases found)
  cases outcome_eq
  exact not_sourceGround_alias cycle source

/-- info: #assert_axioms: checked 7, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms not_groundOfReturnsFromGroundCalls not_groundCallsIn_sharedRefs
  not_groundAllocReturnsFromGroundCalls not_groundPushesReturnsFromGroundCalls
  not_groundCallsClosedCallFromNameSteps not_groundTableReturnsFromNameSteps aliasNames

end CertiLeanTest.Program.GroundSharedPush

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.Counted
import CertiLean.Runtime.Contract.Closing
import CertiLean.Runtime.Contract.BigLets

/-!
# The call of a body with checked drops

The call of a generated function whose body, on the contract route with count steps, drops its
big-number parameters with checked decrements `lean_dec(x)`:

* `State.BigValues`: every heap address among a list of values is a big number below the heap
  frontier (`State.BigAt`); `State.DropsBig.evalArgs`: the arguments of a call on locals of
  `State.DropsBig drops` are `State.BigValues`; `State.BigValues.of_reps`: so are values that
  represent natural numbers or integers in a state below its heap frontier;
* `countedCallIds P`: the locals that the calls of a body of the declarations of `P` pass as
  arguments; `countedBigArguments P`: the precondition of the calls of `P` (`CallsRefineOn`),
  arguments that are `State.BigParams` at the locals that the body of the callee drops or passes
  to a call of `P` (no precondition at the other names); `countedBigArguments_of_dropsBig`: the
  calls of a body on the states with those big numbers are calls of `countedBigArguments P`;
* `DropsKeeps`: the laws of a tie on the counted route with checked drops (`TieKeeps` and the
  count steps); `MpzGhost.Framed.dropsKeeps`: the tie of a framed ghost has them;
  `DropsKeeps.and`: two ties have them together;
* `DropsKeeps.callRunNats`: the call of a body with checked drops, reads of the `Array` table and
  calls of the `Nat` table refines under the counts and every such tie that gives the tie of a
  headed ghost, at calls of the tables that refine under it, on the states of every invariant that
  gives the big numbers at the locals that the body drops, that the steps of the body keep and that
  gives the precondition of the calls of the body; `MpzGhost.Framed.countedInvariantCallRun`: it at
  the tie of the headed ghost of a framed ghost, without calls of the tables;
* `CallArgumentsPre pre drops code`: the arguments of the calls of a body satisfy a precondition
  `pre` in every state with `State.DropsBig drops`; `DropsPre P ids pre`: so do those of each body
  of `P` at the locals that it drops or that `ids` names, and `pre` gives `State.BigParams` there;
  `countedBigArguments_dropsPre`: `countedBigArguments P` is one at `countedCallIds P`;
* `DropsKeeps.dropsCallRun`: from arguments that are `State.BigParams` at the locals that the body
  drops or that a list `ids` names, in the caller state, the call refines under the counts and
  every such tie, when the calls of the body refine from the calls of a precondition `pre` that its
  call arguments satisfy (`CallArgumentsPre`) and its `let`s evaluate to big numbers at those
  locals (`BigLet`); `MpzGhost.Framed.countedDropsCallRun`: it at the tie of the headed ghost of a
  framed ghost, without calls of the table;
* `DropsKeeps.dropsBodiesRefineOn`: the bodies of a module with checked drops and calls of the
  `Array` table refine under every such tie from the calls of such a precondition;
* `DropsKeeps.dropsCallRunNats`, `DropsKeeps.dropsBodiesRefineOnNats`: the same with calls of the
  table of the exported `Nat` runtime functions (`Primitives.withNatCalls`) that refine under the
  tie (`NatCallsRefineAt`); `DropsKeeps.dropsCallRun` is its instance without such calls. The
  calls of the `Nat` table keep the big numbers (`Primitives.KeepsBig.withNatCalls`) and return big
  numbers (`Source.Model.prims_withNatCalls_bigAt`);
* `MpzGhost.Framed.countedDropsBodiesRefineOn`: the bodies of a module, each certified at the same
  `drops`, refine from the calls of such a precondition (`BodiesRefineOn`), at
  `countedBigArguments P` among others;
* `Primitives.KeepsBig.withPartialApply`: the concrete partial application keeps the big numbers;
  `callsRefineOn_closeCalls`: the knot `moduleCallRunOn_of_closedCall` at the closed calls of a
  module (`Primitives.closeCalls`);
* `countedBigLets P names drops`: the test of the `let`s of a body that evaluate to big numbers
  at the locals of `drops` (`countedBigLets_sound`): a destination that no local of `drops` names,
  a value of `bigLetValue P`, or a call of a name of `names`;
* `immediateBigLets P drops`: `countedBigLets P [] drops` with `immediateLetValue` at the dropped
  destinations, whose `let`s are `BigLet`s over the `Array` calls (`BigLet.of_immediateBigLets`);
* `CalleeBodyReadyWith.liftDrops`: a body certified with no checked decrement is certified at
  every `drops`, so the bodies of a module with checked drops can be certified at `drops = true`.

All results are operational refinement statements (claim level (1)) for every program.
-/

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- `state.BigValues values`: every heap address among `values` is a big number below the heap
frontier of `state` (`State.BigAt`). -/
def State.BigValues (state : State) (values : List Value) : Prop :=
  ∀ value ∈ values, ∀ ⦃address : Address⦄, value = .heap address → state.BigAt address

/-- Values that each represent a natural number or an integer (`Source.Model.NatRep`,
`Source.Model.IntRep`) in a state below its heap frontier are `State.BigValues`: a heap address
among them holds a big number (`Source.Model.NatRep.bigAt`, `Source.Model.IntRep.bigAt`). -/
theorem State.BigValues.of_reps {state : State} {values : List Value}
    (bounded : state.HeapBelowNext)
    (reps : ∀ value ∈ values,
      (∃ number, Source.Model.NatRep state number value) ∨
        ∃ number, Source.Model.IntRep state number value) :
    state.BigValues values := fun value member _ heap => by
  subst heap
  rcases reps _ member with ⟨_, rep⟩ | ⟨_, rep⟩
  · exact rep.bigAt bounded
  · exact rep.bigAt bounded

/-- **The arguments of a call on the decremented locals are big numbers.** In a state with
`State.DropsBig drops`, the values (`EvalArgs`) of arguments whose locals are all in `drops` are
`State.BigValues`: an erased argument is no heap address, and a local of `drops` that reads a
heap address reads a big number. -/
theorem State.DropsBig.evalArgs {primitives : Primitives} {drops : List FVarId} {state : State}
    (big : state.DropsBig drops) :
    ∀ {arguments : List (Arg .impure)} {values : List Value},
      (∀ ⦃fvarId : FVarId⦄, Arg.fvar fvarId ∈ arguments → fvarId ∈ drops) →
      EvalArgs (model primitives) state arguments values → state.BigValues values
  | _, _, _, .nil => fun _ member => nomatch member
  | _, _, among, .cons .erased rest => fun value member address heap => by
      rcases List.mem_cons.1 member with rfl | member
      · cases heap
      · exact big.evalArgs (fun _ found => among (List.mem_cons_of_mem _ found)) rest value
          member heap
  | _, _, among, .cons (.fvar read) rest => fun value member address heap => by
      rcases List.mem_cons.1 member with rfl | member
      · subst heap
        exact big (among List.mem_cons_self) read
      · exact big.evalArgs (fun _ found => among (List.mem_cons_of_mem _ found)) rest value
          member heap

/-- **The concrete partial application keeps the big numbers.** Primitives that keep the big
numbers keep them with the partial applications of `globals` (`Primitives.withPartialApply`): a
partial application allocates its closure at the frontier (`State.allocate_keepsBigBelow`). -/
theorem Primitives.KeepsBig.withPartialApply {primitives : Primitives}
    (keeps : primitives.KeepsBig) (globals : GlobalInfo) :
    (primitives.withPartialApply globals).KeepsBig :=
  { keeps with
    partialApply := fun ⟨_, _, _, application⟩ => by
      rw [application.state_eq]
      exact State.allocate_keepsBigBelow _ _ }


/-- **The calls of the `Nat` table keep the big numbers.** Primitives that keep the big numbers
keep them with the calls of the table of the exported `Nat` runtime functions added
(`Primitives.withNatCalls`): a call of the table evaluates a `Nat` literal
(`LiteralEvaluation.keepsBigBelow`). -/
theorem Primitives.KeepsBig.withNatCalls {primitives : Primitives}
    (primitivesKeep : primitives.KeepsBig) : primitives.withNatCalls.KeepsBig :=
  { primitivesKeep with
    call := fun called => called.elim primitivesKeep.call
      fun ⟨_, _, _, _, _, evaluation⟩ => evaluation.keepsBigBelow }

/-- **A call of the `Nat` table returns a big number at every heap address**: its result is the
evaluation of a `Nat` literal (`LiteralEvaluation.bigAt`). -/
theorem _root_.CertiLean.Source.Model.NatCallOp.call_bigAt {name : Name}
    {values : List Value} {state later : State} {result : Value}
    (call : Source.Model.NatCallOp.table.Call name values state later result) {address : Address}
    (heap : result = .heap address) : later.BigAt address :=
  let ⟨_, _, _, _, _, evaluation⟩ := call
  evaluation.bigAt (fun _ => nofun) heap

/-- **The source primitives with the `Nat` table return big numbers at every heap address**, from
a state below its heap frontier: a modeled extern is `Source.Model.Prim.bigAt`, a call of the
table is `Source.Model.NatCallOp.call_bigAt`. -/
theorem _root_.CertiLean.Source.Model.prims_withNatCalls_bigAt {name : Name}
    {values : List Value} {state later : State} {result : Value}
    (step : Source.Model.prims.withNatCalls.call name values state later result)
    (bounded : state.HeapBelowNext) {address : Address} (heap : result = .heap address) :
    later.BigAt address :=
  step.elim (fun primitive => Source.Model.Prim.bigAt primitive bounded heap)
    fun call => Source.Model.NatCallOp.call_bigAt call heap
end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- `countedCallIds P code`: the locals that the full applications of the names of declarations
of `P` among the `let` declarations of a body of the contract route with count steps
(`ContractLine.countedLets`) pass as arguments, in order. The calls of the other names (the
primitives) refine from all arguments, so their arguments need not be big numbers. -/
def countedCallIds (P : List (Decl .impure)) (code : Code .impure) : List FVarId :=
  (ContractLine.countedLets code).flatMap fun declaration =>
    match declaration.value with
    | .fap name arguments =>
        if P.any fun d => d.name == name then
          arguments.toList.filterMap fun
            | .fvar fvarId => some fvarId
            | _ => none
        else []
    | _ => []

/-- Every local argument of a full application of the name of a declaration of `P` among the
`let` declarations of a body is in `countedCallIds P`. -/
theorem mem_countedCallIds {P : List (Decl .impure)} {code : Code .impure}
    {declaration : LetDecl .impure} (member : declaration ∈ ContractLine.countedLets code)
    {name : Name} {arguments : Array (Arg .impure)}
    (value_eq : declaration.value = .fap name arguments)
    (named : (P.any fun d => d.name == name) = true)
    {fvarId : FVarId} (argument : Arg.fvar fvarId ∈ arguments.toList) :
    fvarId ∈ countedCallIds P code := by
  simp only [countedCallIds, List.mem_flatMap]
  exact ⟨declaration, member, by
    rw [value_eq]; simp only [named, ↓reduceIte]; exact List.mem_filterMap.2 ⟨_, argument, rfl⟩⟩

/-- `countedBigArguments P name values state`: the precondition of the calls of the module `P`
(`CallsRefineOn`): for every declaration of `P` named `name` with a body `code`, the arguments
`values` are `State.BigParams` in `state` at the locals that `code` drops or passes to a call of
`P` (`countedDecIds code ++ countedCallIds P code`). A name that no declaration of `P` has (a
primitive) has no precondition. -/
def countedBigArguments (P : List (Decl .impure)) (name : Name)
    (values : List CertiLean.Runtime.Value) (state : CertiLean.Runtime.State) : Prop :=
  ∀ d ∈ P, d.name = name → ∀ code, d.value = .code code →
    state.BigParams (countedDecIds code ++ countedCallIds P code) d.params.toList values

/-- Values that are `State.BigValues` are `countedBigArguments P` at every name
(`State.BigParams.of_all`). -/
theorem countedBigArguments_of_bigValues {P : List (Decl .impure)} {name : Name}
    {values : List CertiLean.Runtime.Value} {state : CertiLean.Runtime.State}
    (big : state.BigValues values) : countedBigArguments P name values state :=
  fun _ _ _ _ _ => CertiLean.Runtime.State.BigParams.of_all big

/-- A name that no declaration of `P` has has no precondition (`countedBigArguments P`). -/
theorem countedBigArguments_of_not_member {P : List (Decl .impure)} {name : Name}
    (unnamed : (P.any fun d => d.name == name) = false)
    (values : List CertiLean.Runtime.Value) (state : CertiLean.Runtime.State) :
    countedBigArguments P name values state := fun d member same => by
  have := List.any_eq_false.mp unnamed d member
  simp [same] at this

/-- **The calls of a body on the states with big numbers at its dropped and passed locals are
calls of `countedBigArguments P`.** A full application `.fap name arguments` among the `let`s of
`code` (`ContractLine.countedLets`) evaluated (`EvalArgs`) in a state with `State.DropsBig` at
`countedDecIds code ++ countedCallIds P code` has values of `countedBigArguments P name`: a name of
a declaration of `P` passes only locals of `countedCallIds P code` (`mem_countedCallIds`), which
read big numbers (`State.DropsBig.evalArgs`), and any other name has no precondition. -/
theorem countedBigArguments_of_dropsBig {P : List (Decl .impure)} {code : Code .impure}
    {primitives : CertiLean.Runtime.Primitives} {declaration : LetDecl .impure}
    (member : declaration ∈ ContractLine.countedLets code) {name : Name}
    {arguments : Array (Arg .impure)} (value_eq : declaration.value = .fap name arguments)
    {source : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
    (big : source.DropsBig (countedDecIds code ++ countedCallIds P code))
    (evaluated :
      EvalArgs (CertiLean.Runtime.model primitives) source arguments.toList values) :
    countedBigArguments P name values source := by
  cases named : P.any fun d => d.name == name
  · exact countedBigArguments_of_not_member named values _
  · exact countedBigArguments_of_bigValues (big.evalArgs
      (fun _ argument =>
        List.mem_append_right _ (mem_countedCallIds member value_eq named argument))
      evaluated)

/-- `CallArgumentsPre pre drops code`: in every state with `State.DropsBig drops`, the values
(`EvalArgs`) of the arguments of each full application among the `let` declarations of a body of
the contract route with count steps (`ContractLine.countedLets code`) satisfy `pre` at the name of
the callee. -/
def CallArgumentsPre
    (pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop)
    (drops : List FVarId) (code : Code .impure) : Prop :=
  ∀ declaration ∈ ContractLine.countedLets code, ∀ name arguments,
    declaration.value = .fap name arguments →
      ∀ ⦃primitives : CertiLean.Runtime.Primitives⦄ ⦃source : CertiLean.Runtime.State⦄
        ⦃values : List CertiLean.Runtime.Value⦄,
        source.DropsBig drops →
          EvalArgs (CertiLean.Runtime.model primitives) source arguments.toList values →
            pre name values source

/-- `DropsPre P ids pre`: at each declaration of `P` with a body `code`, the arguments of the calls
of the body satisfy `pre` in every state with `State.DropsBig` at the locals that it drops or that
`ids code` names (`calls`, `CallArgumentsPre`), and `pre` at the name of the declaration gives
arguments that are `State.BigParams` at those locals (`big`). -/
structure DropsPre (P : List (Decl .impure)) (ids : Code .impure → List FVarId)
    (pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop) : Prop where
  calls :
    ∀ d ∈ P, ∀ code, d.value = .code code →
      CallArgumentsPre pre (countedDecIds code ++ ids code) code
  big :
    ∀ d ∈ P, ∀ code, d.value = .code code →
      ∀ ⦃arguments : List CertiLean.Runtime.Value⦄ ⦃state : CertiLean.Runtime.State⦄,
        pre d.name arguments state →
          state.BigParams (countedDecIds code ++ ids code) d.params.toList arguments

/-- **`countedBigArguments P` is a precondition of the drops at `countedCallIds P`** (`DropsPre`):
the calls of each body on the states with big numbers at its dropped and passed locals are calls
of `countedBigArguments P` (`countedBigArguments_of_dropsBig`), and it asks `State.BigParams` at
the locals that the body of the callee drops or passes to a call of `P`. -/
theorem countedBigArguments_dropsPre (P : List (Decl .impure)) :
    DropsPre P (countedCallIds P) (countedBigArguments P) where
  calls _ _ _ _ _ member _ _ value_eq _ _ _ holds evaluated :=
    countedBigArguments_of_dropsBig member value_eq holds evaluated
  big _ member _ value _ _ held := held _ member rfl _ value

/-- `countedBigLets P names drops code`: every `let` of a body of the module `P` on the contract
route with count steps (`ContractLine.countedLets`) has a destination whose name no local of
`drops` has, a value of `CertiLean.Runtime.bigLetValue P`, or a value that is a full
application of a name of `names` (`countedBigLets_sound`). -/
def countedBigLets (P : List (Decl .impure)) (names : List Name) (drops : List FVarId)
    (code : Code .impure) : Bool :=
  (ContractLine.countedLets code).all fun declaration =>
    drops.all (fun objectId => decide (objectId.name ≠ declaration.fvarId.name)) ||
      CertiLean.Runtime.bigLetValue P declaration.value ||
      match declaration.value with
      | .fap name _ => names.contains name
      | _ => false

/-- A body that passes `countedBigLets P names drops` has, at each of its `let`s, a destination
whose name no local of `drops` has, a value of `CertiLean.Runtime.bigLetValue P`, or a full
application of a name of `names`. -/
theorem countedBigLets_sound {P : List (Decl .impure)} {names : List Name}
    {drops : List FVarId} {code : Code .impure}
    (checked : countedBigLets P names drops code = true) :
    ∀ declaration ∈ ContractLine.countedLets code,
      (∀ objectId ∈ drops, objectId.name ≠ declaration.fvarId.name) ∨
        CertiLean.Runtime.bigLetValue P declaration.value = true ∨
        ∃ callee arguments, declaration.value = .fap callee arguments ∧ callee ∈ names := by
  intro declaration member
  have test := List.all_eq_true.mp checked declaration member
  simp only [Bool.or_eq_true] at test
  rcases test with (fresh | big) | call
  · exact .inl fun objectId found => of_decide_eq_true (List.all_eq_true.mp fresh objectId found)
  · exact .inr (.inl big)
  · refine .inr (.inr ?_)
    split at call
    · next callee arguments value_eq =>
      exact ⟨callee, arguments, value_eq, List.contains_iff_mem.mp call⟩
    · cases call

/-- `immediateBigLets P drops code`: `code` passes `countedBigLets P [] drops`, and each `let` of
`code` on the contract route with count steps (`ContractLine.countedLets`) whose destination has
the name of a local of `drops` has a value that `CertiLean.Runtime.immediateLetValue` accepts
(`BigLet.of_immediateBigLets`). -/
def immediateBigLets (P : List (Decl .impure)) (drops : List FVarId) (code : Code .impure) :
    Bool :=
  countedBigLets P [] drops code &&
    (ContractLine.countedLets code).all fun declaration =>
      drops.all (fun objectId => decide (objectId.name ≠ declaration.fvarId.name)) ||
        CertiLean.Runtime.immediateLetValue declaration.value

/-- **The `let`s of a body that passes `immediateBigLets` evaluate to big numbers over the `Array`
calls.** Over primitives whose literals and calls are those of the source model, each `let` of a
body `code` on the contract route with count steps that passes `immediateBigLets P drops` is a
`BigLet` at `drops` under every call relation `R` within the closed calls of `P` over the
primitives with the `Array` calls (`Primitives.withArrayCalls`): its destination has the name of no
local of `drops` (`BigLet.of_fresh`), or its value is a value of `bigLetValue P` that
`immediateLetValue` accepts (`BigLet.of_bigLetValueArray`, `immediateLetValue_sound`). It holds
for every program. -/
theorem _root_.CertiLean.Runtime.BigLet.of_immediateBigLets
    {primitives : CertiLean.Runtime.Primitives}
    (literal_eq : primitives.literal = CertiLean.Runtime.LiteralEvaluation RuntimeLimits.lean64)
    (call_eq : primitives.call = Source.Model.Prim)
    {P : List (Decl .impure)} {drops : List FVarId} {code : Code .impure}
    (checked : immediateBigLets P drops code = true)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments state
          finalState result)
    {declaration : LetDecl .impure} (found : declaration ∈ ContractLine.countedLets code) :
    CertiLean.Runtime.BigLet { primitives with call := R } drops declaration := by
  simp only [immediateBigLets, Bool.and_eq_true] at checked
  have test := List.all_eq_true.mp checked.2 declaration found
  simp only [Bool.or_eq_true] at test
  rcases test with fresh | immediate
  · exact CertiLean.Runtime.BigLet.of_fresh fun objectId member =>
      of_decide_eq_true (List.all_eq_true.mp fresh objectId member)
  · rcases countedBigLets_sound checked.1 declaration found with fresh | big | ⟨_, _, _, named⟩
    · exact CertiLean.Runtime.BigLet.of_fresh fresh
    · exact CertiLean.Runtime.BigLet.of_bigLetValueArray literal_eq call_eq
        (CertiLean.Runtime.immediateLetValue_sound immediate) closed big
    · cases named

/--
**The laws of a tie on the counted route with checked drops.** `good` (on a world, a source state
and a target memory) has the laws of `TieKeeps` (`keeps`) and survives the count steps of a body
certified at `counted = true` with checked drops, each from a state with the allocation state
relation: an increment with its count write (`increment`, `KeepsIncrementZero`), the replacement
of a heap object by a constructor object with a store into its block (`replaceStore`,
`KeepsReplaceStore`), a non-final decrement with its count write (`decrement`, `KeepsDecrement`)
and the erasure of a heap object with a free of its block (`release`, `KeepsRelease`), and
target-only activity at every set of identifiers (`preserveTarget`, `KeepsPreserveTarget`).
`MpzGhost.Framed.dropsKeeps` (the tie of a framed ghost) and `DropsKeeps.and` (two ties at once)
are instances.
-/
structure DropsKeeps (projectionIds : ProjectionHeaderClight.Identifiers)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop where
  /-- The laws of `TieKeeps`. -/
  keeps : TieKeeps projectionIds good
  /-- An increment with its count write keeps `good`. -/
  increment : KeepsIncrementZero good
  /-- A replacement by a constructor object with a store into its block keeps `good`. -/
  replaceStore : KeepsReplaceStore good
  /-- A non-final decrement with its count write keeps `good`. -/
  decrement : KeepsDecrement good
  /-- The erasure of a heap object with a free of its block keeps `good`. -/
  release : KeepsRelease good
  /-- Target-only activity that keeps every existing block keeps `good`. -/
  preserveTarget : KeepsPreserveTarget good

/-- Two ties with the laws of the drops keep them together. -/
theorem DropsKeeps.and {projectionIds : ProjectionHeaderClight.Identifiers}
    {good other : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good) (keepsOther : DropsKeeps projectionIds other) :
    DropsKeeps projectionIds fun allocation state memory =>
      good allocation state memory ∧ other allocation state memory where
  keeps := keeps.keeps.and keepsOther.keeps
  increment := fun relation small step effect both =>
    ⟨keeps.increment relation small step effect both.1,
      keepsOther.increment relation small step effect both.2⟩
  replaceStore := fun relation lookup references constructor above stored both =>
    ⟨keeps.replaceStore relation lookup references constructor above stored both.1,
      keepsOther.replaceStore relation lookup references constructor above stored both.2⟩
  decrement := fun relation step effect both =>
    ⟨keeps.decrement relation step effect both.1, keepsOther.decrement relation step effect both.2⟩
  release := fun relation lookup freed both =>
    ⟨keeps.release relation lookup freed both.1, keepsOther.release relation lookup freed both.2⟩
  preserveTarget := fun relation extension preserved both =>
    ⟨keeps.preserveTarget relation extension preserved both.1,
      keepsOther.preserveTarget relation extension preserved both.2⟩

/-- The tie of a framed ghost has the laws of the drops (`MpzGhost.Framed.keeps`,
`.keepsIncrementZero`, `.keepsReplaceStore`, `.keepsDecrement`, `.keepsRelease`,
`.keepsPreserveTarget`). -/
theorem MpzGhost.Framed.dropsKeeps {ghost : MpzGhost} (framed : ghost.Framed)
    (projectionIds : ProjectionHeaderClight.Identifiers) (entry : BlockAllocation) :
    DropsKeeps projectionIds (MpzTied ghost entry) :=
  ⟨framed.keeps projectionIds entry, framed.keepsIncrementZero entry,
    framed.keepsReplaceStore entry, framed.keepsDecrement entry, framed.keepsRelease entry,
    framed.keepsPreserveTarget entry⟩

/--
**The call of a body with checked drops, reads of the `Array` table and calls of the `Nat` table
refines under the counts and every tie with the laws of the drops, on the states of an invariant
that gives the big numbers at the locals that it drops.**

For every tie `good` with the laws of the counted route with checked drops (`keeps`,
`DropsKeeps`) that gives the tie of the headed ghost of a ghost `ghost` (`ties`), every call
relation `R` within the closed calls of `P` over `primitives` with the `Array` calls and the calls
of the table of the exported `Nat` runtime functions (`closed`), whose calls of the `Array` table
(`arrays`, `TableCallsRefineAt`) and of the `Nat` table (`nats`, `NatCallsRefineAt`) refine under
`WithCounts 0 good`, and whose calls of a name that `functions` maps and that no declaration of
`P` has are calls of `primitives` with the `Array` calls (`rows`), and, at the premises of
`MpzGhost.Framed.countedDropsCallRun` without the ones on the big numbers, for every invariant
`invariant` of the source states that gives `State.DropsBig` at the locals that the checked drops
release (`countedDecIds callee.code`, `dropsBig`), that the increments, the scalar and `size_t`
stores, the checked drops (`decKeeps`) and the `let`s of the body (`lets`, `LetPreserves`) keep,
and that holds at the entry of the body from a caller state below its heap frontier (`entered`),
and calls of `R` that refine from the calls of a precondition `pre` (`refined`, `CallsRefineOn`),
also from the arguments that the C functions take (`entries`, `EntriesRun`), that `invariant`
gives at the values of the arguments of each call of the body (`callsPre`;
`countedBigArguments_of_dropsBig` at `countedBigArguments P`): the call is a `ClightCallRunAt`
under `WithCounts 0 good` from the arguments of the parameters that are not void
(`nonvoidEntries`). Without calls of the tables, `closed`, `nats` and `rows` come from the closed
calls of `P` over `primitives` (`Source.closedCall_of_le`, `TableCallsRefineAt.of_closedCall`,
`Source.prim_of_closedCall_outside`). The body simulation is
`CalleeBodyReadyWith.countedFramedLocatedRecursiveOnDrops` at `invariant` and `pre`, with no call
of an exact quotient or of a read of a byte array (`TableCallsRefineAt.of_closedCall`) and, per
checked drop, the tie of the headed ghost (`ties`, `CountedDropReady.of_mpz`); the call is
`ClightCallRunAt.of_locatedRecursiveOn_warm`, and `good` reaches the entry of the callee
(`TieKeeps.preserve`, `TieKeeps.heap`). It holds for every program.
-/
theorem DropsKeeps.callRunNats
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good) {ghost : MpzGhost}
    (ties :
      ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State},
        good allocation state memory → ghost.headed.Ties allocation state.heap memory)
    (checkedProgramInput : program.input = certified.program)
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {drops : Bool}
    (bodyReady :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true [] [] false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCountedWith drops excluded checked callee.code = true)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        @Source.closedCall (CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.withNatCalls.call Source.Model.enter Source.Model.leave
          name arguments state finalState result)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext callee.lowered.function R)
    (nats :
      NatCallsRefineAt (WithCounts 0 good) program runtime projectionIds P primitives
        callee.directContext callee.lowered.function R)
    (rows :
      ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions name = some function → (∀ d ∈ P, d.name ≠ name) →
          R name arguments state finalState result →
            primitives.withArrayCalls.call name arguments state finalState result)
    {invariant : CertiLean.Runtime.State → Prop}
    (dropsBig :
      ∀ {source : CertiLean.Runtime.State}, invariant source →
        source.DropsBig (countedDecIds callee.code))
    (incKeeps :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {count : Nat} {check : Bool}, invariant source →
          CertiLean.Runtime.Increment value count check false source later → invariant later)
    (scalarKeeps :
      ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {wordIndex offset : Nat}
        {type : Expr}, invariant source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            invariant later)
    (usizeKeeps :
      ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {index : Nat}, invariant source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            invariant later)
    (decKeeps :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {check : Bool}, invariant source →
          CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
            invariant later)
    (lets :
      ∀ declaration ∈ ContractLine.countedLets callee.code,
        LetPreserves invariant { primitives with call := R } declaration)
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (refined :
      CallsRefineOn pre (WithCounts 0 good) program runtime projectionIds
        P functions R)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state →
            EntriesRun (ClightCallRunAt (WithCounts 0 good) program
              runtime projectionIds) P name function resultTyped arguments state finalState result)
        P functions R)
    (callsPre :
      ∀ declaration ∈ ContractLine.countedLets callee.code, ∀ name arguments,
        declaration.value = .fap name arguments →
          ∀ ⦃source : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
            invariant source →
              EvalArgs (CertiLean.Runtime.model { primitives with call := R }) source
                arguments.toList values →
                pre name values source)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (entered : state.HeapBelowNext → invariant entryState)
    (execution :
      Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRunAt (WithCounts 0 good) program runtime projectionIds
      callee.lowered.function (GeneratedValueType · callee.declaration.type)
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  have boundHeap : entryState.heap = state.heap :=
    (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
  have boundCall :=
    (Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives) R _ _ _).trans bound
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds reservedValid related casted
  exact
    ClightCallRunAt.of_locatedRecursiveOn_warm callee (primitives := { primitives with call := R })
      (warm := fun _ _ _ => True)
      (invariant := some invariant)
      (fun _ _ _ _ _ _ _ _ _ =>
        CalleeBodyReadyWith.countedFramedLocatedRecursiveOnDrops checkedProgramInput
          baseContext_eq (invariant := some invariant)
          (fun _ _ _ _ _ called =>
            Source.closedCall_of_le (fun _ _ _ _ _ withNats => Or.inl (Or.inl withNats))
              (closed _ _ _ _ _ called))
          keeps.keeps keeps.increment keeps.replaceStore keeps.preserveTarget incKeeps scalarKeeps
          usizeKeeps (within := fun _ _ _ => True) refined.and_true arrays nats
          (TableCallsRefineAt.of_closedCall
            (fun op _ _ _ _ withNats =>
              Source.Model.ExactOp.call_of_withNatCalls (op := op) rfl withNats)
            closed)
          (TableCallsRefineAt.of_closedCall
            (fun op _ _ _ _ withNats =>
              Source.Model.ByteArrayOp.call_of_withExacts (op := op) rfl (Or.inl withNats))
            closed)
          rows bodyReady line
          (entries.imp fun _ _ _ _ _ _ _ ran held =>
            (ran held.1).imp fun _ run => run.of_good (fun _ _ _ holds => holds.1)
              fun _ _ _ holds => ⟨holds, trivial⟩)
          lets callsPre
          (fun _ _ member =>
            CountedDropReady.of_mpz ⟨⟨ghost, ties⟩, keeps.decrement, keeps.release,
              fun holds read lookup => (dropsBig holds member read).2 lookup,
              fun holds _ decrement => decKeeps holds decrement⟩)
          callee.returnTypesReady
          (StaticValues.placed_nil _ (fun _ => .erased) _ _ _) (fun _ static => nomatch static)
          (value := fun _ => .erased) (fun _ cell => nomatch cell) (fun cell => nomatch cell)
          (fun _ cell => nomatch cell) (by intros; trivial) (by intros; trivial)
          (by intros; trivial))
      boundCall
      (SourceStateTyped.of_bindParams callee.parameterTypes typed
        (SourceStateTyped.enter callee.directContext state) bound)
      (fun _ _ _ relation _ => entered relation.sourceWellFormed.heapBelowNext)
      (fun _ _ _ _ _ relation both extension preserved =>
        ⟨both.1.of_bindParams relation bound extension preserved,
          keeps.keeps.heap (keeps.keeps.preserve both.2 relation extension preserved) boundHeap⟩)
      execution (fun _ _ both => ⟨both.1, keeps.keeps.heap both.2 rfl⟩) reserved allocation memory
      argumentValues caller callerLocals callerTemps continuation temporary relation holds
      reservedValid trivial related casted

/--
**The call of a body with checked drops refines under the counts and the tie, on the states of an
invariant that gives the big numbers at the locals that it drops.**

At the premises of `MpzGhost.Framed.countedDropsCallRun` without the ones on the big numbers, for
every invariant `invariant` of the source states that gives `State.DropsBig` at the locals that
the checked drops release (`countedDecIds callee.code`, `dropsBig`), that the increments, the
scalar and `size_t` stores, the checked drops (`decKeeps`) and the `let`s of the body (`lets`,
`LetPreserves`) keep, and that holds at the entry of the body from a caller state below its heap
frontier (`entered`), and calls of `R` that refine from the calls of a precondition `pre`
(`refined`, `CallsRefineOn`), also from the arguments that the C functions take (`entries`,
`EntriesRun`), that `invariant` gives at the values of the arguments of each call of the body
(`callsPre`; `countedBigArguments_of_dropsBig` at `countedBigArguments P`): the call is a
`ClightCallRunAt` under `WithCounts 0 (MpzTied ghost.headed entry)` from the arguments of the
parameters that are not void (`nonvoidEntries`). It is `DropsKeeps.callRunNats` at the tie of the
headed ghost (`MpzGhost.Framed.headed`, `MpzGhost.Framed.dropsKeeps`), whose calls of the `Array`
table and of the `Nat` table do not occur (`TableCallsRefineAt.of_closedCall`). It holds for every
program.
-/
theorem MpzGhost.Framed.countedInvariantCallRun
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (checkedProgramInput : program.input = certified.program)
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {drops : Bool}
    (bodyReady :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true [] [] false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCountedWith drops excluded checked callee.code = true)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    {invariant : CertiLean.Runtime.State → Prop}
    (dropsBig :
      ∀ {source : CertiLean.Runtime.State}, invariant source →
        source.DropsBig (countedDecIds callee.code))
    (incKeeps :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {count : Nat} {check : Bool}, invariant source →
          CertiLean.Runtime.Increment value count check false source later → invariant later)
    (scalarKeeps :
      ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {wordIndex offset : Nat}
        {type : Expr}, invariant source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            invariant later)
    (usizeKeeps :
      ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {index : Nat}, invariant source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            invariant later)
    (decKeeps :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {check : Bool}, invariant source →
          CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
            invariant later)
    (lets :
      ∀ declaration ∈ ContractLine.countedLets callee.code,
        LetPreserves invariant { primitives with call := R } declaration)
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (refined :
      CallsRefineOn pre (WithCounts 0 (MpzTied ghost.headed entry)) program runtime projectionIds
        P functions R)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state →
            EntriesRun (ClightCallRunAt (WithCounts 0 (MpzTied ghost.headed entry)) program
              runtime projectionIds) P name function resultTyped arguments state finalState result)
        P functions R)
    (callsPre :
      ∀ declaration ∈ ContractLine.countedLets callee.code, ∀ name arguments,
        declaration.value = .fap name arguments →
          ∀ ⦃source : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
            invariant source →
              EvalArgs (CertiLean.Runtime.model { primitives with call := R }) source
                arguments.toList values →
                pre name values source)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (entered : state.HeapBelowNext → invariant entryState)
    (execution :
      Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRunAt (WithCounts 0 (MpzTied ghost.headed entry)) program runtime projectionIds
      callee.lowered.function (GeneratedValueType · callee.declaration.type)
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  (framed.headed.dropsKeeps projectionIds entry).callRunNats (fun tied => tied.2)
    checkedProgramInput baseContext_eq bodyReady line
    (fun _ _ _ _ _ called =>
      Source.closedCall_of_le (fun _ _ _ _ _ prim => Or.inl prim)
        (Source.Model.closedCall_withArrayCalls (closed _ _ _ _ _ called)))
    (TableCallsRefineAt.of_closedCall (fun _ _ _ _ _ => id) closed)
    (TableCallsRefineAt.of_closedCall (T := Source.Model.NatCallOp.table)
      Source.Model.NatCallOp.call_of_withArrayCalls
      fun _ _ _ _ _ called => Source.Model.closedCall_withArrayCalls (closed _ _ _ _ _ called))
    (fun _ _ _ _ _ _ _ outside called =>
      Source.prim_of_closedCall_outside outside
        (Source.Model.closedCall_withArrayCalls (closed _ _ _ _ _ called)))
    dropsBig incKeeps scalarKeeps usizeKeeps decKeeps lets refined entries callsPre typed bound
    entered execution

/--
**The call of a body with checked drops and calls of the `Nat` table refines under the counts and
every tie with the laws of the drops, from arguments that are big numbers at the locals that it
drops or passes on.**

At the premises of `DropsKeeps.dropsCallRun`, with `closed`, `arrays` and the new `nats` and `rows`
of `DropsKeeps.callRunNats` (the `let`s keep the big numbers over the calls of
`Primitives.KeepsBig.withNatCalls`): every terminating run of the body under `R` is a
`ClightCallRunAt` under `WithCounts 0 good` from the arguments of the parameters that are not
void. It is `DropsKeeps.callRunNats` at the invariant described at `DropsKeeps.dropsCallRun`. It
holds for every program.
-/
theorem DropsKeeps.dropsCallRunNats
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good) {ghost : MpzGhost}
    (ties :
      ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State},
        good allocation state memory → ghost.headed.Ties allocation state.heap memory)
    (checkedProgramInput : program.input = certified.program)
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {drops : Bool}
    (bodyReady :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true [] [] false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCountedWith drops excluded checked callee.code = true)
    (primitivesKeep : primitives.KeepsBig)
    (free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        @Source.closedCall (CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.withNatCalls.call Source.Model.enter Source.Model.leave
          name arguments state finalState result)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext callee.lowered.function R)
    (nats :
      NatCallsRefineAt (WithCounts 0 good) program runtime projectionIds P primitives
        callee.directContext callee.lowered.function R)
    (rows :
      ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions name = some function → (∀ d ∈ P, d.name ≠ name) →
          R name arguments state finalState result →
            primitives.withArrayCalls.call name arguments state finalState result)
    {ids : List FVarId}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (bigLets :
      ∀ declaration ∈ ContractLine.countedLets callee.code,
        CertiLean.Runtime.BigLet { primitives with call := R }
          (countedDecIds callee.code ++ ids) declaration)
    (refined :
      CallsRefineOn pre (WithCounts 0 good) program runtime projectionIds P functions R)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state →
            EntriesRun (ClightCallRunAt (WithCounts 0 good) program runtime projectionIds) P name
              function resultTyped arguments state finalState result)
        P functions R)
    (calls : CallArgumentsPre pre (countedDecIds callee.code ++ ids) callee.code)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (big :
      state.BigParams (countedDecIds callee.code ++ ids) callee.declaration.params.toList arguments)
    (execution :
      Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRunAt (WithCounts 0 good) program runtime projectionIds
      callee.lowered.function (GeneratedValueType · callee.declaration.type)
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  keeps.callRunNats ties checkedProgramInput baseContext_eq bodyReady line closed
    arrays nats rows
    (invariant := fun source =>
      source.HeapBelowNext ∧ source.DropsBig (countedDecIds callee.code ++ ids))
    (fun holds _ member => holds.2 (List.mem_append_left _ member))
    (fun holds step => step.keepsBigBelow.dropsBig holds)
    (fun holds set => set.keepsBigBelow.dropsBig holds)
    (fun holds set => set.keepsBigBelow.dropsBig holds)
    (fun holds decrement => decrement.keepsBigBelow.dropsBig holds)
    (fun declaration member =>
      CertiLean.Runtime.State.DropsBig.letPreserves_bigLet
        (primitivesKeep.closedCall primitivesKeep.withArrayCalls.withNatCalls.call free
          closed)
        (bigLets declaration member))
    refined entries
    (fun _ member _ _ value_eq _ _ holds => calls _ member _ _ value_eq holds.2)
    typed bound
    (fun bounded =>
      CertiLean.Runtime.State.DropsBig.of_enter_bindParams
        (primitives := { primitives with call := R })
        ((Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives) R _ _ _).trans
          bound)
        bounded big)
    execution

/--
**The call of a body with checked drops refines under the counts and every tie with the laws of
the drops, from arguments that are big numbers at the locals that it drops or passes on.**

For every tie `good` with the laws of the counted route with checked drops (`keeps`,
`DropsKeeps`) that gives the tie of the headed ghost of a ghost `ghost` (`ties`), a checked program
assembled from `certified` (`checkedProgramInput`), a generated callee of a module `P` whose body
is certified at `counted = true`, with no once read and no self tail call and at any `drops`
(`bodyReady`) and passes `ContractLine.checkCountedWith drops` (`line`), primitives that keep the
big numbers (`primitivesKeep`), a module without `del` (`free`), a call relation `R` within the
closed calls of `P` over `primitives` with the `Array` calls (`closed`) whose calls of the table
refine under `WithCounts 0 good` (`arrays`, `TableCallsRefineAt`), a list `ids` of locals, a body
whose `let`s evaluate to big numbers at the destinations that it drops or that `ids` names
(`bigLets`, `BigLet`), calls of a precondition `pre` that refine under `WithCounts 0 good`
(`refined`), also from the arguments that the C functions take (`entries`, `EntriesRun`), where
the arguments of the calls of the body satisfy `pre` in every state with `State.DropsBig` at those
locals (`calls`, `CallArgumentsPre`), and typed arguments that are `State.BigParams` at those
locals in the caller state (`big`): every terminating run of the body under `R` is a
`ClightCallRunAt` under `WithCounts 0 good` from the arguments of the parameters that are not void
(`nonvoidEntries`). It is `DropsKeeps.dropsCallRunNats`, whose calls of the `Nat` table do not
occur (`TableCallsRefineAt.of_closedCall`), which is `DropsKeeps.callRunNats` at the invariant
`State.HeapBelowNext ∧ State.DropsBig (countedDecIds callee.code ++ ids)`, which
`State.KeepsBigBelow.dropsBig` (increments, stores and, with `ReferenceDecrement.keepsBigBelow`,
the checked drops) and `State.DropsBig.letPreserves_bigLet` (the `let`s,
`Primitives.KeepsBig.closedCall` over the calls of `Primitives.KeepsBig.withArrayCalls` and
`Primitives.KeepsBig.withNatCalls`) keep,
which gives the precondition of the calls (`calls`), and which holds at the entry by
`State.DropsBig.of_enter_bindParams`. It holds for every program.
-/
theorem DropsKeeps.dropsCallRun
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good) {ghost : MpzGhost}
    (ties :
      ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State},
        good allocation state memory → ghost.headed.Ties allocation state.heap memory)
    (checkedProgramInput : program.input = certified.program)
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {drops : Bool}
    (bodyReady :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true [] [] false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCountedWith drops excluded checked callee.code = true)
    (primitivesKeep : primitives.KeepsBig)
    (free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments state
          finalState result)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext callee.lowered.function R)
    {ids : List FVarId}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (bigLets :
      ∀ declaration ∈ ContractLine.countedLets callee.code,
        CertiLean.Runtime.BigLet { primitives with call := R }
          (countedDecIds callee.code ++ ids) declaration)
    (refined :
      CallsRefineOn pre (WithCounts 0 good) program runtime projectionIds P functions R)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state →
            EntriesRun (ClightCallRunAt (WithCounts 0 good) program runtime projectionIds) P name
              function resultTyped arguments state finalState result)
        P functions R)
    (calls : CallArgumentsPre pre (countedDecIds callee.code ++ ids) callee.code)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (big :
      state.BigParams (countedDecIds callee.code ++ ids) callee.declaration.params.toList arguments)
    (execution :
      Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRunAt (WithCounts 0 good) program runtime projectionIds
      callee.lowered.function (GeneratedValueType · callee.declaration.type)
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  keeps.dropsCallRunNats ties checkedProgramInput baseContext_eq bodyReady line primitivesKeep free
    (fun _ _ _ _ _ called =>
      Source.closedCall_of_le (fun _ _ _ _ _ prim => Or.inl prim) (closed _ _ _ _ _ called))
    arrays
    (TableCallsRefineAt.of_closedCall (T := Source.Model.NatCallOp.table)
      Source.Model.NatCallOp.call_of_withArrayCalls closed)
    (fun _ _ _ _ _ _ _ outside called =>
      Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ called))
    bigLets refined entries calls typed bound big execution

/--
**The call of a body with checked drops refines under the counts and the tie, from arguments that
are big numbers at the locals that it drops or passes on.**

For a checked program assembled from `certified` (`checkedProgramInput`), a generated callee of a
module `P` whose body is certified at `counted = true`, with no once read and no self tail call
and at any `drops` (`bodyReady`; at `drops = true` it takes the checked decrements
`CalleeBodyReadyWith.checkedDec`) and passes `ContractLine.checkCountedWith drops` (`line`),
primitives that keep the big numbers (`primitivesKeep`), a module without `del` (`free`), a list
`ids` of locals, a body whose `let`s evaluate to big numbers at the destinations that it drops or
that `ids` names (`bigLets`, `BigLet`; `BigLet.of_fresh` for a destination that is neither), and a
ghost with the frame law: every terminating run of the body under a call relation `R` within the
closed calls of `P` whose calls of a precondition `pre` refine under
`WithCounts 0 (MpzTied ghost.headed entry)` (`CallsRefineOn`), also from the arguments that the C
functions take (`entries`, `EntriesRun`), where the arguments of the calls of the body satisfy
`pre` in every state with `State.DropsBig` at those locals (`calls`, `CallArgumentsPre`), entered
with typed arguments that are `State.BigParams` at those locals in the caller state (`big`;
`State.BigParams.of_all` for arguments that are all big numbers), is a `ClightCallRunAt` under
that predicate from the arguments of the parameters that are not void (`nonvoidEntries`). At
`ids = countedCallIds P callee.code` and `pre = countedBigArguments P`, `calls` is
`countedBigArguments_of_dropsBig`. It is `DropsKeeps.dropsCallRun` at the tie of the headed ghost
(`MpzGhost.Framed.headed`, `MpzGhost.Framed.dropsKeeps`), whose calls of the `Array` table do not
occur (`TableCallsRefineAt.of_closedCall`). It holds for every program.
-/
theorem MpzGhost.Framed.countedDropsCallRun
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (checkedProgramInput : program.input = certified.program)
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {drops : Bool}
    (bodyReady :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true [] [] false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCountedWith drops excluded checked callee.code = true)
    (primitivesKeep : primitives.KeepsBig)
    (free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    {ids : List FVarId}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (bigLets :
      ∀ declaration ∈ ContractLine.countedLets callee.code,
        CertiLean.Runtime.BigLet { primitives with call := R }
          (countedDecIds callee.code ++ ids) declaration)
    (refined :
      CallsRefineOn pre (WithCounts 0 (MpzTied ghost.headed entry)) program runtime projectionIds
        P functions R)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state →
            EntriesRun (ClightCallRunAt (WithCounts 0 (MpzTied ghost.headed entry)) program
              runtime projectionIds) P name function resultTyped arguments state finalState result)
        P functions R)
    (calls : CallArgumentsPre pre (countedDecIds callee.code ++ ids) callee.code)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (big :
      state.BigParams (countedDecIds callee.code ++ ids)
        callee.declaration.params.toList arguments)
    (execution :
      Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRunAt (WithCounts 0 (MpzTied ghost.headed entry)) program runtime projectionIds
      callee.lowered.function (GeneratedValueType · callee.declaration.type)
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  (framed.headed.dropsKeeps projectionIds entry).dropsCallRun (fun tied => tied.2)
    checkedProgramInput baseContext_eq bodyReady line primitivesKeep free
    (fun _ _ _ _ _ called => Source.Model.closedCall_withArrayCalls (closed _ _ _ _ _ called))
    (TableCallsRefineAt.of_closedCall (fun _ _ _ _ _ => id) closed) bigLets refined entries calls
      typed bound big
    execution

/--
**The bodies of a module with checked drops refine from the calls on big numbers.**

For a checked program assembled from `certified` (`checkedProgramInput`), a module `P` each of
whose declarations has a generated callee emitted in the context of `resolved`, whose lowered
function `functions` maps its name to, with a body certified at `counted = true`, with no once
read and no self tail call, at the same `drops` (`callees`), that passes
`ContractLine.checkCountedWith drops excluded checked` (`lines`), lists `ids code` of locals of
each body `code`, `let`s that evaluate to big numbers at the destinations that they drop or that
`ids code` names under every call relation within the closed calls of `P` (`bigLets`, `BigLet`), a
precondition `pre` that the arguments of the calls of each body satisfy in every state with
`State.DropsBig` at those locals and that gives `State.BigParams` at those locals of the body of the
callee (`dropsPre`, `DropsPre`), primitives that keep the big numbers (`primitivesKeep`), a module
without `del` (`free`) and a ghost with the frame law: the bodies of `P` refine under
`WithCounts 0 (MpzTied ghost.headed entry)` from the calls of `pre`, from the arguments of their
parameters that are not void (`BodiesRefineOnEntries`). Each body is
`MpzGhost.Framed.countedDropsCallRun`. At `ids = countedCallIds P` and
`pre = countedBigArguments P`, `dropsPre` is `countedBigArguments_dropsPre`. A body may call a
declaration of `P`; `callsRefineEntriesOn_closeCalls` closes the calls. It holds for every
program.
-/
theorem MpzGhost.Framed.countedDropsBodiesRefineOn
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (checkedProgramInput : program.input = certified.program)
    {drops : Bool}
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          true [] [] false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {ids : Code .impure → List FVarId}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (bigLets :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ d ∈ P, ∀ code, d.value = .code code →
          ∀ declaration ∈ ContractLine.countedLets code,
            CertiLean.Runtime.BigLet { primitives with call := R }
              (countedDecIds code ++ ids code) declaration)
    (dropsPre : DropsPre P ids pre)
    (primitivesKeep : primitives.KeepsBig)
    (free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body) :
    BodiesRefineOnEntries pre (WithCounts 0 (MpzTied ghost.headed entry))
      program runtime projectionIds P primitives functions := by
  intro R closed refined entries d member code value function mapped arguments state boundState
    result bodyState typed held bound execution
  obtain ⟨callee, rfl, baseContext_eq, functionLookup, bodyReady⟩ := callees d member
  cases Option.some.inj (functionLookup.symm.trans mapped)
  cases value.symm.trans callee.value
  exact framed.countedDropsCallRun checkedProgramInput baseContext_eq bodyReady
    (lines _ member _ callee.value) primitivesKeep free closed
    (bigLets R closed _ member _ callee.value) refined entries
    (dropsPre.calls _ member _ callee.value) typed bound (dropsPre.big _ member _ callee.value held)
    execution

/--
**The bodies of a module with checked drops and `Array` calls refine under every tie with the laws
of the drops from the calls of a precondition of the drops.**

For every tie `good` with the laws of the drops (`keeps`, `DropsKeeps`) that gives the tie of the
headed ghost of a ghost `ghost` (`ties`), a checked program assembled from `certified`
(`checkedProgramInput`), a module `P` each of whose declarations has a generated callee emitted in
the context of `resolved`, whose lowered function `functions` maps its name to, with a body
certified at `counted = true`, with no once read and no self tail call, at the same `drops`
(`callees`), that passes `ContractLine.checkCountedWith drops excluded checked` (`lines`), whose
calls of the `Array` table refine under `WithCounts 0 good` at every call relation within the
closed calls of `P` over the `Array` calls (`arrays`) and whose `let`s evaluate to big numbers at
the destinations that they drop or that `ids code` names there (`bigLets`, `BigLet`), a
precondition `pre` with `DropsPre P ids pre` (`dropsPre`; `countedBigArguments_dropsPre` at
`countedBigArguments P`), primitives that keep the big numbers (`primitivesKeep`) and a module
without `del` (`free`): the bodies of `P` refine under `WithCounts 0 good` from the calls of `pre`
at the primitives with the `Array` calls, from the arguments of their parameters that are not void
(`BodiesRefineOnEntries`). Each body is `DropsKeeps.dropsCallRun`. It holds for every program.
-/
theorem DropsKeeps.dropsBodiesRefineOn
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good) {ghost : MpzGhost}
    (ties :
      ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State},
        good allocation state memory → ghost.headed.Ties allocation state.heap memory)
    (checkedProgramInput : program.input = certified.program)
    {drops : Bool}
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          true [] [] false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    (arrays :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
            state finalState result) →
        ∀ directContext caller,
          TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
            projectionIds P primitives directContext caller R)
    {ids : Code .impure → List FVarId}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (bigLets :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
            state finalState result) →
        ∀ d ∈ P, ∀ code, d.value = .code code →
          ∀ declaration ∈ ContractLine.countedLets code,
            CertiLean.Runtime.BigLet { primitives with call := R }
              (countedDecIds code ++ ids code) declaration)
    (dropsPre : DropsPre P ids pre)
    (primitivesKeep : primitives.KeepsBig)
    (free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body) :
    BodiesRefineOnEntries pre (WithCounts 0 good) program runtime
      projectionIds P primitives.withArrayCalls functions := by
  have bindParams_eq := Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives)
    primitives.withArrayCalls.call
  intro R closed refined entries d member code value function mapped arguments state boundState
    result bodyState typed held bound execution
  have closedAt :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result :=
    fun _ _ _ _ _ called R' prim body =>
      closed _ _ _ _ _ called R' prim fun d member code value _ _ _ _ _ bound =>
        body d member code value _ _ _ _ _ ((bindParams_eq _ _ _).symm.trans bound)
  obtain ⟨callee, rfl, baseContext_eq, functionLookup, bodyReady⟩ := callees d member
  cases Option.some.inj (functionLookup.symm.trans mapped)
  cases value.symm.trans callee.value
  exact keeps.dropsCallRun ties checkedProgramInput baseContext_eq bodyReady
    (lines _ member _ callee.value) primitivesKeep free closedAt (arrays R closedAt _ _)
    (bigLets R closedAt _ member _ callee.value) refined entries
    (dropsPre.calls _ member _ callee.value) typed ((bindParams_eq _ _ _).symm.trans bound)
    (dropsPre.big _ member _ callee.value held) execution

/--
**The bodies of a module with checked drops and calls of the `Nat` table refine under every tie
with the laws of the drops from the calls of a precondition of the drops.**

At the premises of `DropsKeeps.dropsBodiesRefineOn` without `arrays`, with `bigLets` at the call
relations within the closed calls over the primitives with the `Nat` table, a module whose
lowered functions `functions` maps no name of the table (`natFunctions`), and calls of the table
that refine under `WithCounts 0 good` at every such call relation (`nats`, `NatCallsRefineAt`):
the bodies of `P` refine under `WithCounts 0 good` from the calls of `pre` at the primitives with
the `Nat` table, from the arguments of their parameters that are not void
(`BodiesRefineOnEntries`). Each body is `DropsKeeps.dropsCallRunNats`; the `Array` table is not
called (`TableCallsRefineAt.of_closedCall`: no name of the `Nat` table is one of the `Array` table,
`Source.Model.NatCallOp.name_ne_arrayOp`). It holds for every program.
-/
theorem DropsKeeps.dropsBodiesRefineOnNats
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good) {ghost : MpzGhost}
    (ties :
      ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State},
        good allocation state memory → ghost.headed.Ties allocation state.heap memory)
    (checkedProgramInput : program.input = certified.program)
    {drops : Bool}
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          true [] [] false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {ids : Code .impure → List FVarId}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (bigLets :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            primitives.withNatCalls.call Source.Model.enter Source.Model.leave name arguments state
            finalState result) →
        ∀ d ∈ P, ∀ code, d.value = .code code →
          ∀ declaration ∈ ContractLine.countedLets code,
            CertiLean.Runtime.BigLet { primitives with call := R }
              (countedDecIds code ++ ids code) declaration)
    (dropsPre : DropsPre P ids pre)
    (primitivesKeep : primitives.KeepsBig)
    (free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body)
    (natFunctions : ∀ op : Source.Model.NatCallOp, functions op.name = none)
    (nats :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            primitives.withNatCalls.call Source.Model.enter Source.Model.leave name arguments
            state finalState result) →
        ∀ directContext caller,
          NatCallsRefineAt (WithCounts 0 good) program runtime
            projectionIds P primitives directContext caller R) :
    BodiesRefineOnEntries pre (WithCounts 0 good)
      program runtime projectionIds P primitives.withNatCalls functions := by
  have bindParams_eq := Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives)
    primitives.withNatCalls.call
  intro R closed refined entries d member code value function mapped arguments state boundState
    result bodyState typed held bound execution
  have closedAt :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withNatCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result :=
    fun _ _ _ _ _ called R' prim body =>
      closed _ _ _ _ _ called R' prim fun d member code value _ _ _ _ _ bound =>
        body d member code value _ _ _ _ _ ((bindParams_eq _ _ _).symm.trans bound)
  obtain ⟨callee, rfl, baseContext_eq, functionLookup, bodyReady⟩ := callees d member
  cases Option.some.inj (functionLookup.symm.trans mapped)
  cases value.symm.trans callee.value
  exact keeps.dropsCallRunNats ties checkedProgramInput baseContext_eq bodyReady
    (lines _ member _ callee.value) primitivesKeep free
    (fun _ _ _ _ _ called =>
      Source.closedCall_of_le
        (fun _ _ _ _ _ withNats => Or.elim withNats (fun prim => Or.inl (Or.inl prim)) Or.inr)
        (closedAt _ _ _ _ _ called))
    (TableCallsRefineAt.of_closedCall
      (fun op _ _ _ _ =>
        Source.Model.CallTable.call_of_withTable (T := Source.Model.NatCallOp.table)
          fun op' same => op'.name_ne_arrayOp op same)
      closedAt)
    (nats R closedAt _ _)
    (fun name _ _ _ _ _ found outside called =>
      Or.inl
        (Source.Model.CallTable.call_of_withTable (T := Source.Model.NatCallOp.table)
          (fun op same => by
            change op.name = _ at same; subst same; rw [natFunctions op] at found; cases found)
          (Source.prim_of_closedCall_outside outside (closedAt _ _ _ _ _ called))))
    (bigLets R closedAt _ member _ callee.value) refined entries
    (dropsPre.calls _ member _ callee.value) typed ((bindParams_eq _ _ _).symm.trans bound)
    (dropsPre.big _ member _ callee.value held) execution

/-- **The call knot from the calls of a precondition, at the closed calls of a module.** If the
typed primitive calls refine under `good` from the calls of `pre` and so do the bodies of `P` over
the partial applications of `P` (`BodiesRefineOn`), every typed closed call of `P`
(`Primitives.closeCalls`) refines under `good` from the calls of `pre`: it is
`moduleCallRunOn_of_closedCall` at each call. -/
theorem callsRefineOn_closeCalls
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (primitiveRuns :
      CallsRefineOn pre good program runtime projectionIds P functions primitives.call)
    (bodies :
      BodiesRefineOn pre good program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions) :
    CallsRefineOn pre good program runtime projectionIds P functions
      (primitives.closeCalls P).call :=
  fun _ _ _ _ _ call =>
    moduleCallRunOn_of_closedCall
      (primitives := primitives.withPartialApply (GlobalInfo.ofDecls P)) primitiveRuns bodies call

namespace CalleeBodyReadyWith

/-- A body certified with no checked decrement (`drops = false`) is certified at every `drops`:
`checkedDec` and `externalDec` are the only steps that ask for `drops = true`, and every other
step is the same at both values. -/
theorem liftDrops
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
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    {counted : Bool}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {tails drops : Bool}
    {code : Code .impure}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails false code) :
    CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops code := by
  induction ready with
  | «return» x1 => exact .return x1
  | unreachable x1 x2 => exact .unreachable x1 x2
  | erased x1 x2 x3 x4 _ next => exact .erased x1 x2 x3 x4 next
  | scalarConstructor x1 x2 x3 x4 x5 x6 _ next => exact .scalarConstructor x1 x2 x3 x4 x5 x6 next
  | natural x1 x2 x3 x4 x5 _ next => exact .natural x1 x2 x3 x4 x5 next
  | scalarLiteral x1 x2 x3 _ next => exact .scalarLiteral x1 x2 x3 next
  | box x1 x2 x3 x4 x5 _ next => exact .box x1 x2 x3 x4 x5 next
  | constructor x1 x2 x3 x4 _ next => exact .constructor x1 x2 x3 x4 next
  | constructorSetters x1 x2 x3 x4 x5 x6 x7 _ next =>
      exact .constructorSetters x1 x2 x3 x4 x5 x6 x7 next
  | projection x1 x2 x3 x4 x5 _ next => exact .projection x1 x2 x3 x4 x5 next
  | unboxUInt32 x1 x2 x3 x4 x5 _ next => exact .unboxUInt32 x1 x2 x3 x4 x5 next
  | call x1 x2 x3 x4 x5 _ next => exact .call x1 x2 x3 x4 x5 next
  | externCall x1 x2 x3 x4 x5 x6 _ next => exact .externCall x1 x2 x3 x4 x5 x6 next
  | persistentInc _ next => exact .persistentInc next
  | persistentDec x1 _ next => exact .persistentDec x1 next
  | scalarIf x1 x2 _ next => exact .scalarIf x1 x2 next
  | scalarSwitch x1 x2 x3 _ next => exact .scalarSwitch x1 x2 x3 next
  | inc x1 x2 x3 x4 _ next => exact .inc x1 x2 x3 x4 next
  | pap x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 _ next => exact .pap x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 next
  | groundRead x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 _ next =>
      exact .groundRead x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 next
  | onceRead x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 _ next =>
      exact .onceRead x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 next
  | arrayCall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 _ next =>
      exact .arrayCall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 next
  | selfTail x1 x2 x3 => exact .selfTail x1 x2 x3
  | scalarGroundRead x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 _ next =>
      exact .scalarGroundRead x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 next
  | rowCall x1 x2 x3 x4 x5 _ next => exact .rowCall x1 x2 x3 x4 x5 next
  | selfTailBuffered x1 x2 => exact .selfTailBuffered x1 x2
  | isShared x1 x2 x3 x4 x5 x6 x7 x8 _ next => exact .isShared x1 x2 x3 x4 x5 x6 x7 x8 next
  | setTag x1 x2 x3 _ next => exact .setTag x1 x2 x3 next
  | objectSet x1 x2 x3 _ next => exact .objectSet x1 x2 x3 next
  | unboxNarrow x1 x2 x3 x4 x5 _ next => exact .unboxNarrow x1 x2 x3 x4 x5 next
  | checkedDec allowed | mixedDec allowed | externalDec allowed => exact absurd allowed Bool.false_ne_true
  | ordinaryMemberCall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 _ next =>
      exact .ordinaryMemberCall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 next
  | natCall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 _ next =>
      exact .natCall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 next
  | presentedPrimitiveCall allowed => exact absurd allowed Bool.false_ne_true
  | exactCall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 _ next =>
      exact .exactCall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 next
  | byteArrayCall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 _ next =>
      exact .byteArrayCall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 next

end CalleeBodyReadyWith

end CertiLean.CompCert.V318.Concrete.Runtime

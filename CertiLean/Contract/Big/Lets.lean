/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Contract.Drops

/-!
# The `let`s that evaluate to big numbers

A body with checked drops may drop, or pass to a call, a local that one of its own `let`s binds
(`BigLet`). This module proves, for every program, state and run (not one example), which `let`s
evaluate to a big number at every heap address of their value:

* `LiteralEvaluation.bigAt`: a literal other than a string evaluates to a tagged value, a scalar,
  or one MPZ object allocated at the frontier (`State.allocate_bigAt`);
* `CertiLean.Source.Model.Prim.bigAt`: every step of a modeled extern from a state below its
  heap frontier whose result is a heap address leaves a big number there: an allocated `Nat` or
  `Int` result, or a retained argument (`Int.ofNat`, a remainder by the tagged zero), which
  represents a natural number or an integer and keeps its payload (`State.BigAt.kept`); every
  other result is a tagged value or a scalar;
* `bigLetValue P`: the test of the `let` values whose value is such a big number: the literals
  other than strings and the full applications of a name that no declaration of `P` has;
* `BigLet.of_bigCalls`: under every call relation within the closed calls of `P` over a relation
  whose steps at the name of the value leave big numbers, a `let` whose value passes
  `bigLetValue P` is a `BigLet` for every list of locals: a call of a name outside `P` is a step of
  the relation (`Source.closedCall_cases`). `BigLet.of_bigLetValue` is its instance at the modeled
  externs, and `BigLet.of_bigLetValueArray` at the modeled externs with the `Array` calls, for a
  value that calls no operation of the table whose result can be a heap address
  (`Source.Model.ArrayOp.immediate`, `Source.Model.ArrayOp.Step.not_heap`), which the test
  `immediateLetValue` decides (`immediateLetValue_sound`).
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- **A literal other than a string is a big number at every heap address it evaluates to.** A
`Nat` literal at or above the tagged bound allocates one MPZ object at the frontier
(`State.allocate_bigAt`); a smaller `Nat` literal is a tagged value and the fixed-width literals
are scalars. -/
theorem LiteralEvaluation.bigAt {limits : RuntimeLimits} {literal : LitValue}
    {state later : State} {value : Value}
    (evaluation : LiteralEvaluation limits literal state later value)
    (notString : ∀ text, literal ≠ .str text) {address : Address}
    (heap : value = .heap address) : later.BigAt address := by
  cases evaluation with
  | natMPZ =>
      cases heap
      exact state.allocate_bigAt rfl
  | string => exact absurd rfl (notString _)
  | _ => cases heap

/-- **The modeled externs leave big numbers at the heap addresses they return.** Every step of
`Source.Model.Prim` from a state below its heap frontier whose result is a heap address leaves a
big number there (`State.BigAt`): the `Nat` and `Int` results it allocates hold MPZ payloads
(`LiteralEvaluation.bigAt`, `Source.Model.IntResult`), and a retained argument of `Int.ofNat`, of
an `Int` remainder or of `Nat.mod` by the tagged zero represents a natural number or an integer
(`Source.Model.NatRep.bigAt`, `Source.Model.IntRep.bigAt`) whose payload the increment keeps
(`State.BigAt.kept`). The other steps return tagged values or scalars. -/
theorem _root_.CertiLean.Source.Model.Prim.bigAt {name : Name} {values : List Value}
    {state later : State} {result : Value}
    (step : Source.Model.Prim name values state later result) (bounded : state.HeapBelowNext)
    {address : Address} (heap : result = .heap address) : later.BigAt address := by
  induction step with
  | natAdd _ _ literal | natSub _ _ literal | natMul _ _ literal | natDiv _ _ literal =>
      exact literal.bigAt (fun _ => nofun) heap
  | intNatAbs _ _ literal => exact literal.bigAt (fun _ => nofun) heap
  | intOfNat rep evaluated =>
      rcases evaluated with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
      · subst heap
        exact rep.bigAt bounded
      · cases heap
        exact State.allocate_bigAt _ rfl
  | intArith reps eval evaluated =>
      unfold Source.Model.IntOp.Result at evaluated
      split at evaluated
      · rename_i retained
        obtain ⟨rfl, increment⟩ := evaluated
        cases heap
        exact ((Source.Model.IntOp.rep_of_retained? retained reps eval).bigAt bounded).kept
          (increment.keepsBigBelow bounded).2.1
      · rcases evaluated with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · cases heap
        · cases heap
          exact State.allocate_bigAt _ rfl
  | @natMod _ _ _ _ dividendValue _ _ rep _ evaluated =>
      unfold Source.Model.NatModResult at evaluated
      split at evaluated
      · rename_i retained
        obtain ⟨rfl, increment⟩ := evaluated
        cases heap
        have dividend : dividendValue = Value.heap address := by
          unfold Source.Model.natModRetained? at retained
          split at retained
          · cases retained
            rfl
          · cases retained
        subst dividend
        exact (rep.bigAt bounded).kept (increment.keepsBigBelow bounded).2.1
      · exact evaluated.bigAt (fun _ => nofun) heap
  | cAlias _ _ _ inner => exact inner bounded heap
  | row call =>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := Source.Model.rowCall?_eq_some call
      cases heap
  | _ =>
      first
        | (simp [Source.Model.boolVal] at heap; done)
        | (rename_i literal; exact literal.bigAt (fun _ => nofun) heap)

/-- The operations of the `Array` table whose result is never a heap address: a tagged value
(`Array.size`, `String.utf8ByteSize`, `String.Pos.Raw.next`, `String.Pos.Raw.prev`,
`String.Pos.next`, `String.length`, `String.Pos.Raw.next'`) or a scalar (`Array.usize`,
`String.decEq`, `String.Pos.Raw.get`, `String.getUTF8Byte`, `String.decodeChar`,
`String.Pos.Raw.atEnd`, `String.Pos.Raw.get'` and the comparisons of string slices), and the
aliases `String.Internal.*` of these. -/
def _root_.CertiLean.Source.Model.ArrayOp.immediate : Source.Model.ArrayOp → Bool
  | .size | .usize | .utf8ByteSize | .decEq | .utf8Get | .utf8Next | .utf8Prev | .utf8Byte
  | .decodeChar | .posNext | .atEnd | .length | .rawNextFast | .rawGetFast | .memcmp | .memcmpLt
  | .memcmpCompare | .internalLength | .internalGet | .internalNext | .internalAtEnd
  | .internalByte => true
  | _ => false

/-- A step of an operation of `immediate` returns no heap address. -/
theorem _root_.CertiLean.Source.Model.ArrayOp.Step.not_heap {op : Source.Model.ArrayOp}
    (immediate : op.immediate = true) {values : List Value} {state later : State} {result : Value}
    (step : op.Step values state later result) (address : Address) : result ≠ .heap address := by
  rintro rfl
  cases op <;> simp [Source.Model.ArrayOp.immediate] at immediate <;>
    simp [Source.Model.ArrayOp.Step, Source.Model.ArrayOp.MemcmpStep] at step

/-- The `let` values of a body of the module `P` whose value is a big number at every heap address
it evaluates to (`BigLet.of_bigCalls`): the literals other than strings and the full
applications of a name that no declaration of `P` has. -/
def bigLetValue (P : List (Decl .impure)) : LetValue .impure → Bool
  | .lit (.str _) => false
  | .lit _ => true
  | .fap name _ => !(P.any fun d => d.name == name)
  | _ => false

/-- **The `let`s of `bigLetValue` evaluate to big numbers at every relation whose calls of their
names do.** Under every call relation `R` within the closed calls of `P` over a relation `prim`
(`Source.closedCall`), a `let` whose value passes `bigLetValue P` is a `BigLet` for every list
`drops` when every step of `prim` at the name of its value from a state below its heap frontier
leaves a big number at the heap address it returns (`calls`): a literal is
`LiteralEvaluation.bigAt`, and a full application of a name that no declaration of `P` has is a
step of `prim` (`Source.closedCall_cases`). -/
theorem BigLet.of_bigCalls {primitives : Primitives}
    (literal_eq : primitives.literal = LiteralEvaluation RuntimeLimits.lean64)
    {P : List (Decl .impure)} {prim R : Source.CallRel (model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := model primitives) P prim Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    {drops : List FVarId} {declaration : LetDecl .impure}
    (big : bigLetValue P declaration.value = true)
    (calls : ∀ name arguments, declaration.value = .fap name arguments →
      ∀ ⦃values : List Value⦄ ⦃state later : State⦄ ⦃result : Value⦄,
        prim name values state later result → state.HeapBelowNext →
          ∀ ⦃address : Address⦄, result = .heap address → later.BigAt address) :
    BigLet { primitives with call := R } drops declaration := by
  have main : ∀ {state evaluatedState : (model { primitives with call := R }).State}
      {type : Expr} {letValue : LetValue .impure}
      {value : (model { primitives with call := R }).Value},
      bigLetValue P letValue = true →
      (∀ name arguments, letValue = .fap name arguments →
        ∀ ⦃values : List Value⦄ ⦃state later : State⦄ ⦃result : Value⦄,
          prim name values state later result → state.HeapBelowNext →
            ∀ ⦃address : Address⦄, result = .heap address → later.BigAt address) →
      State.HeapBelowNext state →
        EvalLet (model { primitives with call := R }) state type letValue evaluatedState value →
          ∀ {address : Address}, value = .heap address → State.BigAt evaluatedState address := by
    intro state evaluatedState type letValue value big calls bounded evaluation address heap
    cases evaluation with
    | literal evaluated =>
        rename_i literalValue
        have literal :
            LiteralEvaluation RuntimeLimits.lean64 literalValue state evaluatedState value := by
          rw [← literal_eq]
          exact evaluated
        exact literal.bigAt (fun text same => by subst same; simp [bigLetValue] at big) heap
    | fullApply _ called =>
        rcases Source.closedCall_cases (closed _ _ _ _ _ called) with
          primitive | ⟨d, member, named, -⟩
        · exact calls _ _ rfl primitive bounded heap
        · subst named
          have found : (P.any fun other => other.name == d.name) = true :=
            List.any_eq_true.2 ⟨d, member, Name.beq_iff_eq.2 rfl⟩
          have rejected : (!(P.any fun other => other.name == d.name)) = true := big
          rw [found] at rejected
          exact absurd rejected (by decide)
    | _ => simp [bigLetValue] at big
  intro _ _ _ _ _ _ holds evaluation _ _ heap
  exact main big calls holds.1 evaluation heap

/-- **The `let`s of `bigLetValue` evaluate to big numbers.** For primitives whose literals and
calls are those of the source model, under every call relation `R` within the closed calls of
`P` (`Source.closedCall`), a `let` whose value passes `bigLetValue P` is a `BigLet` for every list
`drops`: `BigLet.of_bigCalls` at the steps of the modeled externs (`Source.Model.Prim.bigAt`). -/
theorem BigLet.of_bigLetValue {primitives : Primitives}
    (literal_eq : primitives.literal = LiteralEvaluation RuntimeLimits.lean64)
    (call_eq : primitives.call = Source.Model.Prim)
    {P : List (Decl .impure)} {R : Source.CallRel (model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    {drops : List FVarId} {declaration : LetDecl .impure}
    (big : bigLetValue P declaration.value = true) :
    BigLet { primitives with call := R } drops declaration :=
  BigLet.of_bigCalls literal_eq closed big (by
    intro _ _ _ _ _ _ _ step bounded _ heap
    rw [call_eq] at step
    exact step.bigAt bounded heap)

/-- The test of the `let` values that call no operation of the `Array` table whose result can be a
heap address: a full application of the name of an operation of the table passes when the
operation is `Source.Model.ArrayOp.immediate`; every other value passes. -/
def immediateLetValue : LetValue .impure → Bool
  | .fap name _ => Source.Model.ArrayOp.all.all fun op => op.name != name || op.immediate
  | _ => true

/-- A value that passes `immediateLetValue` calls no operation of the table outside
`Source.Model.ArrayOp.immediate`: the premise `immediate` of `BigLet.of_bigLetValueArray`. -/
theorem immediateLetValue_sound {value : LetValue .impure}
    (immediate : immediateLetValue value = true) (name : Name) (arguments : Array (Arg .impure))
    (value_eq : value = .fap name arguments) (op : Source.Model.ArrayOp) (named : op.name = name) :
    op.immediate = true := by
  subst value_eq named
  simpa using List.all_eq_true.mp immediate op (Source.Model.ArrayOp.mem_all op)

/-- **The `let`s of `bigLetValue` evaluate to big numbers over the `Array` calls.** For primitives
whose literals and calls are those of the source model, a `let` whose value calls no operation of
the table outside `Source.Model.ArrayOp.immediate` (`immediate`) and passes `bigLetValue P` is a
`BigLet` for every list `drops` under every call relation `R` within the closed calls of `P` over
the primitives with the `Array` calls (`Primitives.withArrayCalls`): a call of a
modeled extern is `Source.Model.Prim.bigAt`, and a call of an operation of the table returns no
heap address (`Source.Model.ArrayOp.Step.not_heap`). A value that passes `immediateLetValue` meets
`immediate` (`immediateLetValue_sound`). -/
theorem BigLet.of_bigLetValueArray {primitives : Primitives}
    (literal_eq : primitives.literal = LiteralEvaluation RuntimeLimits.lean64)
    (call_eq : primitives.call = Source.Model.Prim)
    {drops : List FVarId} {declaration : LetDecl .impure}
    (immediate : ∀ name arguments, declaration.value = .fap name arguments →
      ∀ op : Source.Model.ArrayOp, op.name = name → op.immediate = true)
    {P : List (Decl .impure)} {R : Source.CallRel (model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := model primitives) P primitives.withArrayCalls.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    (big : bigLetValue P declaration.value = true) :
    BigLet { primitives with call := R } drops declaration := by
  refine BigLet.of_bigCalls literal_eq closed big fun name arguments value_eq => ?_
  intro values state later result step bounded address heap
  rcases step with primitive | ⟨op, named, step⟩
  · rw [call_eq] at primitive
    exact primitive.bigAt bounded heap
  · exact absurd heap (step.not_heap (immediate name arguments value_eq op named) address)

end CertiLean.Runtime

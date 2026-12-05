/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Source.ClaimCalls
import LeanCodegen.Source.ClaimExternal
import LeanCodegen.Runtime.Header.Inline.CallSite
import LeanCodegen.Tactic.Header.ClaimCalls
import LeanCodegen.Tactic.Header.UInt32
import LeanCodegen.Tactic.Axioms

/-!
# Tests for level 3 at Clight across internal calls

A program with the header function `lean_uint32_add` and the function
`addOne x = lean_uint32_add(x, 1)` that calls it (the Clight1 body of
`tests/LeanCodegenTest/Codegen/HeaderCall.lean`'s `addOne`, with the parameter `x` in memory):

* `calledClosed`: the set of the two functions is closed under calls (`CallsClosed`), by
  `callsClosed_of_definitions` from the function table of the program;
* `addOne_deterministic`: every execution of `clightSystem` from a call of `addOne` with a call
  continuation is deterministic up to its end (`clightSystem_deterministic_of_externalCallsClosed`
  with no external function, through `CallsClosed.externalCallsClosed`);
* `add_totalCorrect`: level (3) of `lean_uint32_add` at `UInt32.add` through
  `totalCorrect_of_externalCallsClosed` with the set of the two functions and no external
  function;
* `addOne_computes`: the call of `addOne` on `a` `Computes` `UInt32.add a 1`, by
  `computes_of_callsReturn` from the row theorem `UInt32.computes_add`;
* `addOne_totalCorrect`: level (3) of `addOne` at the Lean definition `fun a => a + 1`, by
  `totalCorrect_of_computes_callsClosed` with the set of the two functions;
* the `example` after it: the same claim by `totalCorrect_of_computes_silent` from
  `addOne_computes` at the runtime interface with no external call, with no set closed under
  calls (the proof that `certify` gives on the call route, `Tactic.Codegen.Calls.silentTotal`).

The file first states four retired theorems of `Source.ClaimCalls` for a set closed under internal
calls (determinism, the end of a rebased run, level (3) for a relation and for `clightOutputs`),
each proved from its form in `Source.ClaimExternal` with no external function.
-/

-- The statements of the four retired theorems of `Source.ClaimCalls` for a set closed under
-- internal calls, each proved from its form across internal and external calls
-- (LeanCodegen/Source/ClaimExternal.lean) with no external function
-- (`CallsClosed.externalCallsClosed`).
namespace LeanCodegenTest.InternalCalls.LeanCodegen.Source.Claim

open _root_.LeanCodegen
open _root_.LeanCodegen.Source
open _root_.LeanCodegen.Source.Claim
open _root_.LeanCodegen.CompCert.V318
open _root_.LeanCodegen.CompCert.V318.Concrete
open _root_.LeanCodegen.CompCert.V318.Concrete.Laws
open _root_.LeanCodegen.EmitC

/-- **Determinism across internal calls.** When `S` is closed under calls in
`clightModel program runtime` with the Clight1 entry and `function` is in `S`, the executions of
`clightSystem program runtime function` from a call with a call continuation are deterministic up
to their end: `clightSystem_deterministic_of_externalCallsClosed` with no external function. -/
theorem clightSystem_deterministic_of_callsClosed {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {S : Clight.Function → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.CallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S callee)
    {function : Clight.Function} (hfunction : S function) {x : ClightCall program runtime}
    (hk : x.continuation.IsCall) :
    (clightSystem program runtime function).Deterministic x :=
  clightSystem_deterministic_of_externalCallsClosed closed.externalCallsClosed (fun h => h.elim)
    hfunction hk

/-- An execution of a call of a function of `S` that returns `v` to `stop`, from a state of
`CallsState` with the bottom `stop`, rebased onto the call continuation of the call `x`, is an
execution of `clightSystem` from `x` that ends with `v`: `clightSystem_ends_of_externalCallsSteps`
with no external function, from the state `.internal hq` of `ExternalCallsState`. -/
theorem clightSystem_ends_of_callsSteps {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {S : Clight.Function → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.CallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S callee)
    {function : Clight.Function} {x : ClightCall program runtime} (hk : x.continuation.IsCall)
    {q : ClightSemantics.State (clightModel program runtime)}
    (hq : ClightSemantics.CallsState (Clight1FunctionEntry program runtime) S callee .stop q)
    {traces : List (clightModel program runtime).Trace} {v : Concrete.Value}
    {memory : Memory.State}
    (steps : ClightSemantics.Steps (clightModel program runtime)
      (Clight1FunctionEntry program runtime) q traces (.returning v .stop memory)) :
    (clightSystem program runtime function).Ends x (q.rebase x.continuation) v :=
  clightSystem_ends_of_externalCallsSteps closed.externalCallsClosed hk (.internal hq) steps

/-- **Level 3 at Clight across internal calls, for results represented by a relation.** When `S`
is closed under calls (`ClightSemantics.CallsClosed`) in `clightModel program runtime` with the
Clight1 entry, `function` is in `S`, and every represented call of `function` has a run that
returns a value that `Rep` relates to `f a` (the existential form), every execution of
`clightSystem` from a represented call with a call continuation ends, and every outcome at which it
ends represents `f a`. `stop` says that `I` does not depend on the continuation:
`totalCorrect_of_externalCallsClosed_values` with no external function. -/
theorem totalCorrect_of_callsClosed_values {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {S : Clight.Function → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.CallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S callee)
    {function : Clight.Function} (hfunction : S function)
    {I : Inputs A (ClightCall program runtime)}
    (stop : ∀ a x, I.Rep a x → I.Rep a { x with continuation := .stop })
    {Rep : B → Concrete.Value → Prop} {distinguishes : ∀ b b' v, Rep b v → Rep b' v → b = b'}
    {f : A → B}
    (h : ReturnsCorrectly (clightRun program runtime function) I
      (clightValueOutputs program runtime Rep distinguishes) f) :
    TotalCorrect (clightSystem program runtime function) (I.atCalls stop)
      (clightValueOutputs program runtime Rep distinguishes) f :=
  totalCorrect_of_externalCallsClosed_values closed.externalCallsClosed (fun h => h.elim) hfunction
    stop (fun _ _ _ h => h) h

/-- **Level 3 at Clight across internal calls.** `totalCorrect_of_externalCallsClosed` with no
external function, for the outputs `clightOutputs program runtime out inj`. -/
theorem totalCorrect_of_callsClosed {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {S : Clight.Function → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.CallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S callee)
    {function : Clight.Function} (hfunction : S function)
    {I : Inputs A (ClightCall program runtime)}
    (stop : ∀ a x, I.Rep a x → I.Rep a { x with continuation := .stop })
    {out : B → Concrete.Value} {inj : ∀ b b', out b = out b' → b = b'} {f : A → B}
    (h : ReturnsCorrectly (clightRun program runtime function) I
      (clightOutputs program runtime out inj) f) :
    TotalCorrect (clightSystem program runtime function) (I.atCalls stop)
      (clightOutputs program runtime out inj) f :=
  totalCorrect_of_externalCallsClosed closed.externalCallsClosed (fun h => h.elim) hfunction stop h

end LeanCodegenTest.InternalCalls.LeanCodegen.Source.Claim

-- The statement of the retired `ClightSemantics.CallsState.step` (the section variables written
-- out), which `clightSystem_deterministic_of_callsClosed` and `clightSystem_ends_of_callsSteps`
-- above use, proved from `ExternalCallsState.step`
-- (LeanCodegen/CompCert/V318/Semantics/DeterministicExternal.lean) with no external function
-- (`CallsClosed.externalCallsClosed`).
namespace LeanCodegenTest.InternalCalls.LeanCodegen.CompCert.V318.ClightSemantics

open _root_.LeanCodegen.CompCert.V318
open _root_.LeanCodegen.CompCert.V318.ClightSemantics

/-- When `S` is closed under calls and `bottom` is a call continuation, a step from a state of
`CallsState functionEntry S callee bottom` that does not return to `bottom` reaches a state of
`CallsState functionEntry S callee bottom`. -/
theorem CallsState.step {model : Model} {callee : Clight.Expr → Bool}
    {functionEntry : FunctionEntry model} {S : Clight.Function → Prop} {bottom : Continuation model}
    (closed : CallsClosed model functionEntry S callee)
    (hbottom : bottom.IsCall) {state target : State model} {trace : model.Trace}
    (h : CallsState functionEntry S callee bottom state)
    (hnot : ∀ value memory, state ≠ .returning value bottom memory)
    (hstep : Step model functionEntry state trace target) :
    CallsState functionEntry S callee bottom target :=
  match ExternalCallsState.step closed.externalCallsClosed hbottom (.internal h) hnot hstep with
  | .internal h' => h'
  | .external hE _ _ => False.elim hE

end LeanCodegenTest.InternalCalls.LeanCodegen.CompCert.V318.ClightSemantics

namespace LeanCodegenTest.Source.ClaimCalls

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.Source.Claim
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.Tactic.Header

/-- The first parameter of `lean_uint32_add`, also the parameter `x` of `addOne`. -/
def first : Clight.Ident := .one

/-- The second parameter of `lean_uint32_add`. -/
def second : Clight.Ident := .bit0 .one

/-- The global name of `lean_uint32_add`. -/
def addName : Clight.Ident := .bit1 .one

/-- The global name of `addOne`. -/
def addOneName : Clight.Ident := .bit0 (.bit0 .one)

/-- The result temporary of `addOne`. -/
def temporary : Clight.Ident := .bit1 (.bit0 .one)

/-- `lean_uint32_add`: `return a1+a2;`. -/
def addFunction : Clight.Function := UIntHeaderClight.add .uint32 first second

/-- The callee expression `lean_uint32_add`: the global `addName` at the function type of
`addFunction`. -/
def addCallee : Clight.Expr := .variable addName (ClightSemantics.functionType addFunction)

/-- `addOne x = lean_uint32_add(x, 1)`:
`uint32_t addOne(uint32_t x) { t = lean_uint32_add(x, 1U); return t; }`. -/
def addOne : Clight.Function where
  returnType := UIntHeaderClight.uint32Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(first, UIntHeaderClight.uint32Type)]
  variables := []
  temporaries := [(temporary, UIntHeaderClight.uint32Type)]
  body := .sequence
    (.call (some temporary) addCallee
      [.variable first UIntHeaderClight.uint32Type, .constInt 1 UIntHeaderClight.uint32Type])
    (.return (some (.tempVariable temporary UIntHeaderClight.uint32Type)))

/-- The program of `lean_uint32_add` and `addOne`. -/
def callInput : Clight.ProgramInput where
  compositeTypes := []
  definitions := [(addName, .function (.internal addFunction)),
    (addOneName, .function (.internal addOne))]
  publicNames := [addOneName]
  main := addOneName

/-- `callInput` with its empty composite environment. -/
def callProgram : CheckedProgram where
  input := callInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- The functions of the program. -/
def Called (function : Clight.Function) : Prop := function = addFunction ∨ function = addOne

open Classical in
/-- The callee predicate of the program: the expression `addCallee`. -/
noncomputable def isAddCallee (expression : Clight.Expr) : Bool := decide (expression = addCallee)

variable {runtime : Concrete.Runtime.Interface}

/-- `Called` is closed under calls with `isAddCallee` in `clightModel callProgram runtime` with
the Clight1 entry. -/
theorem calledClosed :
    ClightSemantics.CallsClosed (clightModel callProgram runtime)
      (Clight1FunctionEntry callProgram runtime) Called isAddCallee := by
  refine callsClosed_of_definitions (by decide) ?_ ?_
  · rintro _ (rfl | rfl)
    · rfl
    · simp [addOne, isAddCallee, Clight.Statement.callsWithin]
  · intro expression h
    have h : expression = addCallee := @of_decide_eq_true _ (Classical.propDecidable _) h
    subst h
    refine ⟨addName, addFunction, rfl, by simp [callProgram, callInput], Or.inl rfl, ?_⟩
    rintro _ (rfl | rfl) <;> decide

/-- Every execution of `clightSystem callProgram runtime addOne` from a call with a call
continuation is deterministic up to its end. -/
theorem addOne_deterministic {x : ClightCall callProgram runtime} (hk : x.continuation.IsCall) :
    (clightSystem callProgram runtime addOne).Deterministic x :=
  clightSystem_deterministic_of_externalCallsClosed calledClosed.externalCallsClosed
    (fun h => h.elim) (Or.inr rfl) hk

/-- Every execution of `lean_uint32_add` from a call on `a` and `b` with a call continuation ends
with `UInt32.add a b`, by `totalCorrect_of_externalCallsClosed` with `Called` and no external
function. -/
theorem add_totalCorrect :
    TotalCorrect (clightSystem callProgram runtime addFunction)
      (clightCallInputs callProgram runtime fun p : UInt32 × UInt32 => [.int p.1, .int p.2])
      (clightOutputs callProgram runtime Concrete.Value.int uint32Value_injective)
      fun p => UInt32.add p.1 p.2 :=
  totalCorrect_of_externalCallsClosed calledClosed.externalCallsClosed (fun h => h.elim)
    (Or.inl rfl) (fun _ _ h => h)
    (returnsCorrectly_of_clight uint32Value_injective fun p initialMemory continuation =>
      let ⟨finalMemory, _, run⟩ :=
        UInt32.computes_add (by decide : first ≠ second) p.1 p.2 initialMemory
      let ⟨traces, steps⟩ := run continuation
      ⟨traces, finalMemory, steps⟩)

/-- The call of `addOne` on `a` `Computes` `UInt32.add a 1`, by `computes_of_callsReturn`: the
arguments `x` and `1U` evaluate to `a` and `1` (`evalArgs?`), the call of `lean_uint32_add` on
them `Computes` `UInt32.add a 1` (`UInt32.computes_add`, the theorem of its row), and `return t;`
returns it (`execStmt?`). -/
theorem addOne_computes (a : UInt32) :
    Computes callProgram runtime addOne [.int a] (.int (UInt32.add a 1)) :=
  computes_of_callsReturn (by decide) (byValueType_of_all rfl) rfl
    ⟨UIntWidth.uint32.castedValue a, trivial⟩
    fun _ => .sequence <| .call (callee := addFunction)
      ⟨by decide, by simp [callProgram, callInput], by decide⟩
      (fun _ => by header_exec [evalArgs?, addOne, addFunction, first, UIntHeaderClight.add,
        UIntHeaderClight.binaryOperation, UIntHeaderClight.binaryFunction,
        UIntHeaderClight.Width.uint32])
      (UInt32.computes_add (by decide : first ≠ second) a 1)
      (.next <| .tail fun _ => by header_exec [addOne, temporary])

/-- **Level 3 of a body that calls a header function.** Every execution of `addOne` from a call on
`a` with a call continuation, from every memory, ends, and every outcome at which it ends is
`a + 1` (the Lean definition `addOne x = x + 1`), by `totalCorrect_of_computes_callsClosed` with
`Called` and `addOne_computes`. -/
theorem addOne_totalCorrect :
    TotalCorrect (clightSystem callProgram runtime addOne)
      (clightCallInputs callProgram runtime fun a : UInt32 => [.int a])
      (clightOutputs callProgram runtime Concrete.Value.int uint32Value_injective)
      fun a => a + 1 :=
  totalCorrect_of_computes_callsClosed calledClosed (Or.inr rfl) uint32Value_injective
    addOne_computes

-- `addOne_totalCorrect` with no set closed under calls: `totalCorrect_of_computes_silent` from
-- `addOne_computes` at `runtime.silent`.
example :
    TotalCorrect (clightSystem callProgram runtime addOne)
      (clightCallInputs callProgram runtime fun a : UInt32 => [.int a])
      (clightOutputs callProgram runtime Concrete.Value.int uint32Value_injective)
      fun a => a + 1 :=
  totalCorrect_of_computes_silent uint32Value_injective addOne_computes

#assert_axioms prefix LeanCodegenTest.Source.ClaimCalls
#assert_axioms prefix LeanCodegenTest.InternalCalls.LeanCodegen.Source.Claim
#assert_axioms prefix LeanCodegenTest.InternalCalls.LeanCodegen.CompCert.V318.ClightSemantics

end LeanCodegenTest.Source.ClaimCalls

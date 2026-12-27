/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.IntOfNat
public import CertiLean.EndToEnd.Closing.ClosedInit

/-!
# The initializer of an object once cell whose closed term is a small `Int` literal

A closed term `def c : Int := 7` compiles to the body
`let x := 7; let y := Int.ofNat x; return y`, which `constructorsCheck` rejects (its call of
`Int.ofNat` is not a call of a once cell). This module gives the premise `ObjectInitRefines` of
the object cold claim for such bodies, for every program:

* `intLiteral? code`: a constant-time check that `code` is exactly that body at a literal
  `n < 2 ^ 31`, and `intLiteral?_some`, the shape it accepts;
* `ClosedInitRun.of_intLiteral`: every source run of such a body, in the model of the top-half
  primitives whose calls of the declaration run its body, keeps the state and returns
  `.tagged n` (when the declaration is not itself named `Int.ofNat`);
  `ClosedInitRun.intLiteral` is the converse: such a run exists from every state;
* `ObjectInitRefines.of_intLiteral`: the premise `ObjectInitRefines` at `ClosedInitRun` from an
  initializer that computes the tagged word of `n` (`Computes`), at an IR type that the emitter
  prints as an object.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- The literal `n` of a body `let x := n; let y := Int.ofNat x; return y` with `n < 2 ^ 31`,
the body of a closed term that is a small `Int` literal; `none` on every other body. The check
looks at three nodes only. -/
def intLiteral? : Code .impure → Option Nat
  | .let first (.let second (.return returned)) =>
      match first.value, second.value with
      | .lit (.nat n), .fap name args =>
          match args.toList with
          | [.fvar argument] =>
              if name = ``Int.ofNat ∧ argument.name = first.fvarId.name ∧
                  returned.name = second.fvarId.name ∧ n < 2 ^ 31 then some n else none
          | _ => none
      | _, _ => none
  | _ => none

/-- The bodies that `intLiteral?` accepts at `n`: `let x := n; let y := Int.ofNat x; return y`
with `n < 2 ^ 31`, the variables compared by name. -/
theorem intLiteral?_some {code : Code .impure} {n : Nat} (literal : intLiteral? code = some n) :
    ∃ first second returned args argument,
      code = .let first (.let second (.return returned)) ∧ first.value = .lit (.nat n) ∧
      second.value = .fap ``Int.ofNat args ∧ args.toList = [.fvar argument] ∧
      argument.name = first.fvarId.name ∧ returned.name = second.fvarId.name ∧ n < 2 ^ 31 := by
  unfold intLiteral? at literal
  split at literal
  next first second returned =>
    split at literal
    next m name args firstValue secondValue =>
      split at literal
      next argument arguments =>
        split at literal
        next holds =>
          obtain ⟨rfl, named, returnedNamed, small⟩ := holds
          cases literal
          exact ⟨first, second, returned, args, argument, rfl, firstValue, secondValue, arguments,
            named, returnedNamed, small⟩
        next => cases literal
      next => cases literal
    next => cases literal
  next => cases literal

/-- **The source runs of a small `Int` literal.** For a body accepted by `intLiteral?` at `n`, of
a declaration not named `Int.ofNat`, every run of `ClosedInitRun declaration code` from `state`
keeps the state and returns `.tagged n`: the literal is an immediate, and `Int.ofNat` of an
immediate below `2 ^ 31` is the same immediate (`Source.Model.Prim.intOfNat_inv`). -/
theorem ClosedInitRun.of_intLiteral {declaration : Decl .impure} {code : Code .impure} {n : Nat}
    (literal : intLiteral? code = some n) (other : declaration.name ≠ ``Int.ofNat)
    {state initialized : CertiLean.Runtime.State} {result : SourceValue}
    (run : ClosedInitRun declaration code state initialized result) :
    n < 2 ^ 31 ∧ initialized = state ∧ result = .tagged n := by
  obtain ⟨first, second, returned, args, argument, rfl, firstValue, secondValue, arguments,
    named, returnedNamed, small⟩ := intLiteral?_some literal
  obtain ⟨bodyState, execution, rfl⟩ := run
  have boundEq : CertiLean.Runtime.smallNatBound RuntimeLimits.lean64 = 2 ^ 63 :=
    CertiLean.Runtime.smallNatBound_lean64
  obtain ⟨entered, firstResult, firstStep, next⟩ := (Exec.let_iff _ _ _ _ _ _).mp execution
  rw [firstValue] at firstStep
  have evaluated : CertiLean.Runtime.LiteralEvaluation RuntimeLimits.lean64 (.nat n)
      (Source.Model.enter state) entered firstResult := EvalLet.literal_inv firstStep
  have immediate : entered = Source.Model.enter state ∧
      firstResult = CertiLean.Runtime.Value.tagged n := by
    match evaluated with
    | .natImmediate _ => exact ⟨rfl, rfl⟩
    | .natMPZ large => rw [boundEq] at large; omega
  obtain ⟨rfl, rfl⟩ := immediate
  obtain ⟨called, secondResult, secondStep, last⟩ := (Exec.let_iff _ _ _ _ _ _).mp next
  rw [secondValue] at secondStep
  obtain ⟨values, evaluatedArguments, call⟩ :
      ∃ values, EvalArgs _ _ args.toList values ∧
        (CertiLean.Runtime.model (Source.Model.prims.closeCalls [declaration])).call
          ``Int.ofNat values _ called secondResult := by
    match secondStep with
    | .fullApply evaluatedArguments call => exact ⟨_, evaluatedArguments, call⟩
  rw [arguments] at evaluatedArguments
  have read : values = [CertiLean.Runtime.Value.tagged n] := by
    match evaluatedArguments with
    | .cons (.fvar read) .nil =>
      simp only [CertiLean.Runtime.model, CertiLean.Runtime.State.read,
        CertiLean.Runtime.State.write, named, ite_true] at read
      cases read
      rfl
  subst read
  rcases Source.closedCall_cases call with prim | ⟨d, member, declared, -⟩
  · obtain ⟨va, m, same, represented, outcome⟩ := Source.Model.Prim.intOfNat_inv prim
    cases same
    rcases represented with ⟨-, equal⟩ | ⟨-, _, _, equal, -⟩
    · cases equal
      rcases outcome with ⟨-, rfl, rfl⟩ | ⟨large, -⟩
      · obtain ⟨final, readFinal, returnedEq⟩ := (Exec.return_iff _ _ _ _ _).mp last
        simp only [CertiLean.Runtime.model, CertiLean.Runtime.State.read,
          CertiLean.Runtime.State.write, returnedNamed, ite_true] at readFinal
        cases returnedEq
        cases readFinal
        exact ⟨small, rfl, rfl⟩
      · omega
    · cases equal
  · obtain rfl := List.mem_singleton.mp member
    exact (other declared).elim

/-- **A source run of every small `Int` literal.** For a body accepted by `intLiteral?` at `n`,
`ClosedInitRun declaration code` runs from every state back to the same state and returns
`.tagged n`: the satisfiable instance of the premises of `ClosedInitRun.of_intLiteral`. -/
theorem ClosedInitRun.intLiteral {declaration : Decl .impure} {code : Code .impure} {n : Nat}
    (literal : intLiteral? code = some n) (state : CertiLean.Runtime.State) :
    ClosedInitRun declaration code state state (CertiLean.Runtime.Value.tagged n) := by
  obtain ⟨first, second, returned, args, argument, rfl, firstValue, secondValue, arguments,
    named, returnedNamed, small⟩ := intLiteral?_some literal
  have boundEq : CertiLean.Runtime.smallNatBound RuntimeLimits.lean64 = 2 ^ 63 :=
    CertiLean.Runtime.smallNatBound_lean64
  let tagged := CertiLean.Runtime.Value.tagged n
  let entered := Source.Model.enter state
  let written := CertiLean.Runtime.State.write entered first.fvarId tagged
  refine ⟨CertiLean.Runtime.State.write written second.fvarId tagged, ?_, rfl⟩
  refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨entered, tagged, ?_, ?_⟩
  · rw [firstValue]
    exact .literal (.natImmediate (by rw [boundEq]; omega))
  refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨written, tagged, ?_, ?_⟩
  · rw [secondValue]
    have read : CertiLean.Runtime.State.read written argument = some tagged := by
      simp only [written, CertiLean.Runtime.State.read, CertiLean.Runtime.State.write, named,
        ite_true]
    refine .fullApply (values := [tagged]) ?_ ?_
    · rw [arguments]
      exact .cons (.fvar read) .nil
    · exact Source.closedCall_prim
        (Source.Model.Prim.intOfNat
          (Or.inl ⟨by unfold Source.Model.bound; rw [boundEq]; omega, rfl⟩)
          (Or.inl ⟨Or.inl small, rfl, rfl⟩))
  refine (Exec.return_iff _ _ _ _ _).mpr ⟨tagged, ?_, rfl⟩
  simp only [CertiLean.Runtime.model, CertiLean.Runtime.State.read,
    CertiLean.Runtime.State.write, returnedNamed, ite_true]

/--
**The initializer premise of an object once whose closed term is a small `Int` literal.**

For the initializer `function` of a once cell, without parameters, that computes a word `word`
from no argument in `clightModel program (dispatcher program)` (`Computes`), the tagged word of
`n`, whose closed term has the declaration `declaration`, not named `Int.ofNat`, and a body
accepted by `intLiteral?` at `n`, at an IR type `type` that the emitter prints as an object, the
premise `ObjectInitRefines` of the object cold claim holds at the source runs
`ClosedInitRun declaration code`: each keeps the state and returns `.tagged n`
(`ClosedInitRun.of_intLiteral`), which is the Clight call run of `function`
(`OnceInitRefines.of_computes`), an object whose reach is a constructor reach. This holds for
every program, initializer and closed term.
-/
theorem ObjectInitRefines.of_intLiteral {program : CheckedProgram} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} {type : Lean.Expr} {n : Nat} {word : Value}
    (parameters : function.parameters = []) (literal : intLiteral? code = some n)
    (other : declaration.name ≠ ``Int.ofNat)
    (computes :
      CertiLean.Runtime.Header.Inline.Computes program (dispatcher program) function [] word)
    (tagged : word = .long (taggedWord n))
    (object : Direct.ofImpureType type = .ok Surface.CType.leanObjectPointer) :
    ObjectInitRefines program function (ClosedInitRun declaration code) type := by
  subst tagged
  refine ⟨parameters, fun {state initialized result} run => ?_⟩
  obtain ⟨small, rfl, rfl⟩ := ClosedInitRun.of_intLiteral literal other run
  have fits : n < CertiLean.Runtime.smallNatBound RuntimeLimits.lean64 := by
    rw [CertiLean.Runtime.smallNatBound_lean64]; omega
  have reach : ConstructorReach initialized.heap (.tagged n) := .tagged n
  exact ⟨(OnceInitRefines.of_computes parameters computes
      (fun _ => ⟨.tagged n fits, trivial⟩)).2 initialized,
    rfl, (reach.typed object).1, (reach.typed object).2, reach⟩

end CertiLean.EndToEnd

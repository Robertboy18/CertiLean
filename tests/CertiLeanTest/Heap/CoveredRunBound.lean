/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Covered.RunBound
import CertiLean.Tactic.Axioms

/-!
# Tests for the closed calls at cost relations from constant-cost bodies

Scope: one instance of `callContractBoundWith_closedCall_meetAt`.

* `empty_boundContract`: at the module with no signature, every program, primitive call relation,
  heap kind, cost relation and family of constant-cost signatures: the premises `declaration_eq`,
  `distinct`, `calls` and `body` hold (no signature), `primitive` holds (no name has a
  signature), and the closed calls keep `CallContractBoundWith`.
* `lowered_ready`: `CoveredRunReady.costsLe` at the signatures that give one name `self` a cost
  `c` at most its cost: every covered body stays covered (every program, body and headroom).
* `selfCall_once`: a `let` of a full application of `self` before a `return` calls `self` at most
  once (one code shape, every name and arguments).
* `ready_at_cost`: `CoveredRunReady.costsLe` and `CoveredRunReady.selfCostAdd` at the signatures
  that give `self` any cost `c`: a covered body whose paths call `self` at most `n` times stays
  covered from `n * (c - cost)` more headroom (every program, body, headroom and cost).
* `resetLet_raised`: `ResetBodyReady.selfCostAdd` at one call `let` of `self` (through
  `selfCall_once`): its cost grows by at most `d` (every program, signature and `d`).
* `resetLet_split`: `ResetBodyReady.selfCostSplit` at the same `let`: it takes a share `k ≤ 1`
  of the bound, at a cost at most `cost + k * d` (every program, signature and `d`).
* `joins_raised`, `joins_cheaper`, `joins_at_cost`: `CoveredJoinsReadyWith.selfCostAdd`,
  `costsLe` and `atSelfCost` at a body with one self call `let`, or at any body back from a dearer
  self signature (every program, signature, headroom and cost).
* `knownDec_fits`: `CountsFit.decrementKnown` at a `dec` with a known object count of the
  primitives, through their `DecrementRefinement` (every primitives, value, count and state).
* `slowArm_fits`: `CountsFit.maskedFields` at the slow arm `inc z; dec x; jmp j` of one
  incremented local (one code shape, every primitives, state and headroom).
-/

namespace CertiLeanTest.Heap.CoveredRunBound

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

theorem empty_boundContract {moduleName : Name} {declarationNames : Array Name}
    {output : String} {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary} {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} (primitives : Runtime.Primitives)
    (P : List (Decl .impure))
    (bounds : CountedSignature certified program runtime → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → Nat → Prop)
    (atCost : Nat → Name → Option (CountedSignature certified program runtime))
    (kind : CertiLean.Runtime.Payload → Prop) :
    CertiLean.Runtime.CallContractBoundWith (CertiLean.Runtime.State.KindHeap kind)
      (signatureFlagsBounds (fun _ => none) bounds)
      (signatureObjects (certified := certified) (program := program) (runtime := runtime)
        fun _ => none)
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) :=
  callContractBoundWith_closedCall_meetAt (atCost := atCost) (fun _ _ none_eq => nomatch none_eq)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ none_eq => nomatch none_eq)
    (fun _ _ none_eq => nomatch none_eq) (fun _ _ none_eq => nomatch none_eq)

theorem lowered_ready {moduleName : Name} {declarationNames : Array Name}
    {output : String} {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary} {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {owned : List FVarId} {code : Code .impure} {self : Name}
    {signature : CountedSignature certified program runtime} {c : Nat}
    (signature_eq : signatures self = some signature) (le : c ≤ signature.cost)
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned code) :
    CoveredRunReady certified program runtime projectionIds primitives directContext
      returnType caller
      (fun name => if name = self then some { signature with cost := c } else signatures name)
      frame finalHeadroom headroom owned code :=
  ready.costsLe fun name other other_eq => by
    by_cases same : name = self
    · subst same
      rw [signature_eq] at other_eq
      cases other_eq
      exact ⟨{ signature with cost := c }, by simp, rfl, le⟩
    · exact ⟨other, by simp [same, other_eq], rfl, Nat.le_refl _⟩

theorem selfCall_once {self : Name} {declaration : LetDecl .impure}
    {arguments : Array (Arg .impure)} (value_eq : declaration.value = .fap self arguments)
    (result : FVarId) : SelfCallsAtMost self 1 (.let declaration (.return result)) :=
  .selfCall value_eq .return (Nat.le_refl _)

theorem ready_at_cost {moduleName : Name} {declarationNames : Array Name}
    {output : String} {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary} {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {owned : List FVarId} {code : Code .impure} {self : Name}
    {signature : CountedSignature certified program runtime} {n : Nat} (c : Nat)
    (signature_eq : signatures self = some signature) (calls : SelfCallsAtMost self n code)
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned code) :
    CoveredRunReady certified program runtime projectionIds primitives directContext
      returnType caller
      (fun name => if name = self then some { signature with cost := c } else signatures name)
      frame finalHeadroom (headroom + n * (c - signature.cost)) owned code := by
  by_cases le : c ≤ signature.cost
  · exact (lowered_ready signature_eq le ready).mono (Nat.le_add_right _ _)
  · have raised := ready.selfCostAdd (d := c - signature.cost) signature_eq calls
    have cost_eq : signature.cost + (c - signature.cost) = c := by omega
    rw [cost_eq] at raised
    exact raised

theorem resetLet_raised {moduleName : Name} {declarationNames : Array Name}
    {output : String} {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary} {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {directContext : Direct.Context}
    {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {held held' : List FVarId} {declaration : LetDecl .impure} {cost : Nat} {self : Name}
    {signature : CountedSignature certified program runtime} {arguments : Array (Arg .impure)}
    (d : Nat) (result : FVarId) (signature_eq : signatures self = some signature)
    (value_eq : declaration.value = .fap self arguments)
    (ready :
      ResetBodyReady certified program runtime directContext caller signatures held [declaration]
        held' cost) :
    ∃ cost', cost' ≤ cost + d ∧
      ResetBodyReady certified program runtime directContext caller
        (fun name => if name = self then some { signature with cost := signature.cost + d }
          else signatures name)
        held [declaration] held' cost' := by
  have raised := ready.selfCostAdd (d := d) signature_eq (selfCall_once value_eq result)
  rw [Nat.one_mul] at raised
  exact raised

/-- `ResetBodyReady.selfCostSplit` at one call `let` of `self` before a `return`. -/
theorem resetLet_split {moduleName : Name} {declarationNames : Array Name}
    {output : String} {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary} {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {directContext : Direct.Context}
    {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {held held' : List FVarId} {declaration : LetDecl .impure} {cost : Nat} {self : Name}
    {signature : CountedSignature certified program runtime} {arguments : Array (Arg .impure)}
    (d : Nat) (result : FVarId) (signature_eq : signatures self = some signature)
    (value_eq : declaration.value = .fap self arguments)
    (ready :
      ResetBodyReady certified program runtime directContext caller signatures held [declaration]
        held' cost) :
    ∃ k cost', k ≤ 1 ∧ cost' ≤ cost + k * d ∧
      ResetBodyReady certified program runtime directContext caller
        (fun name => if name = self then some { signature with cost := signature.cost + d }
          else signatures name)
        held [declaration] held' cost' := by
  obtain ⟨k, cost', bound, costBound, -, raised⟩ :=
    ready.selfCostSplit (d := d) (rest := .return result) signature_eq
      (selfCall_once value_eq result)
  exact ⟨k, cost', bound, costBound, raised⟩

/-- `CoveredJoinsReadyWith.selfCostAdd` at a body that calls `self` once: a self cost larger by
`d` is paid by `d` more headroom. -/
theorem joins_raised {moduleName : Name} {declarationNames : Array Name}
    {output : String} {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary} {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat} {resetCalls : Bool}
    {fact : CertiLean.Runtime.State → Prop} {declaration : LetDecl .impure} {self : Name}
    {signature : CountedSignature certified program runtime} {arguments : Array (Arg .impure)}
    (d : Nat) (result : FVarId) (signature_eq : signatures self = some signature)
    (value_eq : declaration.value = .fap self arguments)
    (ready :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom fact
        (.let declaration (.return result))) :
    CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller
      (fun name => if name = self then some { signature with cost := signature.cost + d }
        else signatures name)
      frame finalHeadroom resetCalls (headroom + d) fact (.let declaration (.return result)) :=
  ready.selfCostAdd signature_eq (selfCall_once value_eq result) (by omega)

/-- `CoveredJoinsReadyWith.costsLe` back from a dearer self signature: a body ready at the self
cost `signature.cost + d` is ready at `signatures` from the same headroom. -/
theorem joins_cheaper {moduleName : Name} {declarationNames : Array Name}
    {output : String} {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary} {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat} {resetCalls : Bool}
    {fact : CertiLean.Runtime.State → Prop} {code : Code .impure} {self : Name}
    {signature : CountedSignature certified program runtime} (d : Nat)
    (signature_eq : signatures self = some signature)
    (ready :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller
        (fun name => if name = self then some { signature with cost := signature.cost + d }
          else signatures name)
        frame finalHeadroom resetCalls headroom fact code) :
    CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom resetCalls headroom fact code := by
  refine ready.costsLe (fun name raised raised_eq => ?_) (Nat.le_refl _)
  by_cases same : name = self
  · subst same
    simp only [↓reduceIte] at raised_eq
    cases raised_eq
    exact ⟨signature, signature_eq, rfl, Nat.le_add_right _ _⟩
  · simp only [same, ↓reduceIte] at raised_eq
    exact ⟨raised, raised_eq, rfl, Nat.le_refl _⟩

/-- `CoveredJoinsReadyWith.atSelfCost` at a body that calls `self` once: any self cost `c` is paid
by `c - signature.cost` more headroom. -/
theorem joins_at_cost {moduleName : Name} {declarationNames : Array Name}
    {output : String} {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary} {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat} {resetCalls : Bool}
    {fact : CertiLean.Runtime.State → Prop} {declaration : LetDecl .impure} {self : Name}
    {signature : CountedSignature certified program runtime} {arguments : Array (Arg .impure)}
    (c : Nat) (result : FVarId) (signature_eq : signatures self = some signature)
    (value_eq : declaration.value = .fap self arguments)
    (ready :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom fact
        (.let declaration (.return result))) :
    CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller
      (fun name => if name = self then some { signature with cost := c } else signatures name)
      frame finalHeadroom resetCalls (headroom + (c - signature.cost)) fact
      (.let declaration (.return result)) :=
  ready.atSelfCost c signature_eq (selfCall_once value_eq result) (by omega)

/-- `CountsFit.decrementKnown` at a `dec x 1 check false (some objects)` step of the primitives: the
room of every count stays. -/
theorem knownDec_fits {primitives : Runtime.Primitives} {headroom objects : Nat}
    {value : CertiLean.Runtime.Value} {check : Bool} {source later : CertiLean.Runtime.State}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (fits : CountsFit headroom source)
    (step : primitives.decrement value 1 check false (some objects) source later) :
    CountsFit headroom later :=
  fits.decrementKnown (decrementRefinement.decrement step)

/-- `CountsFit.maskedFields` at the slow arm `inc z; dec x; jmp j #[.erased, c]`: room for one
more count reaches the jump with the room of the rest. -/
theorem slowArm_fits {primitives : Runtime.Primitives} {headroom : Nat} {j x c z : FVarId}
    {joins : JoinEnv} {state : CertiLean.Runtime.State}
    {outcome : ExecResult (Runtime.model primitives)}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (fits : CountsFit (headroom + 1) state)
    (execution :
      Exec (Runtime.model primitives) joins state
        (.inc z 1 true false (.dec x 1 true false none (.jmp j #[.erased, .fvar c]))) outcome) :
    ∃ later args, CountsFit headroom later ∧
      Exec (Runtime.model primitives) joins later (.jmp j args) outcome :=
  CountsFit.maskedFields (x := x) (c := c) (fuel := 2) (masked := [z]) decrementRefinement
    (by simp [Source.Ownership.maskedFields]) fits execution

/-- info: #assert_axioms: checked 11, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms empty_boundContract lowered_ready selfCall_once ready_at_cost resetLet_raised
  resetLet_split joins_raised joins_cheaper joins_at_cost knownDec_fits
  slowArm_fits

end CertiLeanTest.Heap.CoveredRunBound

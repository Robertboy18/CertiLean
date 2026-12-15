/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.OwnedPapPaths

/-!
# Instances of the premises of the callee runs that inspect a parameter on every path

`CasesOnPathsWith.fact_of_exec`, `CasesOnPathsWith.fact_of_body` and
`CasesOnPathsWith.keptFacts_of_closedCall` assume a `PathsFact blocks fact` and a code that is
`CasesOnPathsWith blocks x`. Besides the library instance `PathsFact.constructors`, the examples
below give, at blocks of any alternatives (`fun _ => True`, so `default` arms included):

* a `PathsFact` whose fact is that a heap value of the inspected local is an object of the heap;
* with a payload below `2^32` of a tagged value (a premise), that fact is the discriminant of any
  kind `ObjectHeaderDiscriminant` that `ObjectTagCalleeRuns.of_headers` asks;
* a `cases` block on `x` with only a `default` arm, which is `CasesOnPathsWith (fun _ => True) x`
  and not `CasesOnPaths x`.

They hold for every state, value, local and arm.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean

/-- At blocks of any alternatives, the fact that a heap value of the inspected local is an object
of the heap is a `PathsFact`: a block reads the header of the object (`Value.caseTag?`), and an
earlier state with the same payloads at the same addresses has an object there. -/
example :
    PathsFact (fun _ => True) fun state value =>
      ∀ address, value = .heap address → ∃ object, state.heap address = some object := by
  refine ⟨?_, ?_⟩
  · intro state value alternatives tag body _ _ _ caseTag _ address same
    subst same
    cases lookup : state.heap address with
    | none => simp [CertiLean.Runtime.Value.caseTag?, lookup] at caseTag
    | some object => exact ⟨object, rfl⟩
  · intro state later value payloads held address same
    obtain ⟨_, lookup⟩ := held address same
    obtain ⟨before, beforeLookup, _⟩ := payloads lookup
    exact ⟨before, beforeLookup⟩

/-- That fact, with a payload below `2^32` of a tagged value, gives the discriminant of any kind
of an object value. -/
example {state : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (object : value.IsObject)
    (held : ∀ address, value = .heap address → ∃ object, state.heap address = some object)
    (fits : ∀ payload, value = .tagged payload → payload < UInt32.size) :
    ObjectHeaderDiscriminant state value := by
  cases value with
  | tagged payload => exact .tagged payload (fits payload rfl)
  | heap address =>
      obtain ⟨found, lookup⟩ := held address rfl
      exact .heap address found lookup
  | scalar _ => exact absurd object (by simp [CertiLean.Runtime.Value.IsObject])

/-- A `cases` block on `x` with only a `default` arm is `CasesOnPathsWith` at blocks of any
alternatives. -/
example (typeName : Name) (resultType : Expr) (x : FVarId) (arm : Code .impure) :
    CasesOnPathsWith (fun _ => True) x
      (.cases (.mk typeName resultType x #[.default arm])) :=
  .block rfl trivial

/-- The same block is not `CasesOnPaths x`: its alternative names no constructor, and its arm is
not a block on `x` when the arm is a `return`. -/
example (typeName : Name) (resultType : Expr) (x y : FVarId) :
    ¬ CasesOnPaths x (.cases (.mk typeName resultType x #[.default (.return y)])) := by
  intro paths
  cases paths with
  | block _ constructors =>
      obtain ⟨_, constructor, _⟩ := constructors (.default (.return y)) (by simp [Cases.alts])
      simp [AltConstructor] at constructor
  | arms armsOnPaths =>
      have arm := armsOnPaths (.default (.return y)) (by simp [Cases.alts])
      cases arm

end CertiLean.CompCert.V318.Concrete.Runtime

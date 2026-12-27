/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Model

/-!
# Adding external-call rules to a runtime interface

Every operational runtime layer extends a base interface by a set of rules for
named external calls, keeping the base trace type. `externalUnion runtime added`
is that extension. If `runtime` already admits every rule of `added`, the
extension is `runtime` itself (`externalUnion_eq_of_included`): this is how a
step lemma proved for `L.extend base` transfers to any runtime that includes
the rules of `L`. `externalCall_externalUnion_left` and
`externalCall_externalUnion_right` give the two kinds of call of the union: a
call of `runtime` and a rule of `added`.

A layer's rules are given at every runtime (`Rules`); `Includes rules runtime` states that
every rule, read at `runtime`, is an external call of `runtime`. For rules that read only the
trace type and the empty trace (`Transported`: a rule at `externalUnion runtime added` is a
rule at `runtime`), `includes_externalUnion`, `Includes.lift` and `Includes.externalUnion_eq`
prove once, for every layer, that the layer's extension includes its rules, that adding further
rules keeps them, and that extending a runtime that includes them gives back the runtime.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- The interface whose external calls are those of `runtime` or of `added`. -/
def externalUnion
    (runtime : Runtime.Interface)
    (added :
      Clight.ExternalFunction → List Value → Memory.State →
        runtime.Trace → Value → Memory.State → Prop) :
    Runtime.Interface where
  Trace := runtime.Trace
  emptyTrace := runtime.emptyTrace
  externalCall :=
    fun external arguments memory trace result finalMemory =>
      runtime.externalCall external arguments memory trace result
          finalMemory ∨
        added external arguments memory trace result finalMemory

/-- Every call of `runtime` is a call of `externalUnion runtime added`. -/
theorem externalCall_externalUnion_left
    {runtime : Runtime.Interface}
    {added :
      Clight.ExternalFunction → List Value → Memory.State →
        runtime.Trace → Value → Memory.State → Prop}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : runtime.Trace} {result : Value}
    (call : runtime.externalCall external arguments memory trace result finalMemory) :
    (externalUnion runtime added).externalCall external arguments memory trace result
      finalMemory :=
  Or.inl call

/-- Every rule of `added` is a call of `externalUnion runtime added`. -/
theorem externalCall_externalUnion_right
    {runtime : Runtime.Interface}
    {added :
      Clight.ExternalFunction → List Value → Memory.State →
        runtime.Trace → Value → Memory.State → Prop}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : runtime.Trace} {result : Value}
    (call : added external arguments memory trace result finalMemory) :
    (externalUnion runtime added).externalCall external arguments memory trace result
      finalMemory :=
  Or.inr call

/-- Adding rules that `runtime` already admits gives back `runtime`. -/
theorem externalUnion_eq_of_included
    {runtime : Runtime.Interface}
    {added :
      Clight.ExternalFunction → List Value → Memory.State →
        runtime.Trace → Value → Memory.State → Prop}
    (included :
      ∀ {external : Clight.ExternalFunction}
        {arguments : List Value}
        {memory : Memory.State}
        {trace : runtime.Trace}
        {result : Value}
        {finalMemory : Memory.State},
        added external arguments memory trace result finalMemory →
          runtime.externalCall external arguments memory trace result
            finalMemory) :
    externalUnion runtime added = runtime := by
  cases runtime with
  | mk Trace emptyTrace externalCall =>
      have calls :
          (fun external arguments memory trace result finalMemory =>
            externalCall external arguments memory trace result
                finalMemory ∨
              added external arguments memory trace result finalMemory) =
            externalCall := by
        funext external arguments memory trace result finalMemory
        exact propext ⟨fun call => call.elim id included, Or.inl⟩
      unfold externalUnion
      dsimp only
      rw [calls]

/-- External-call rules given at every runtime interface, over its trace type. -/
abbrev Rules : Type 1 :=
  (runtime : Runtime.Interface) → Clight.ExternalFunction → List Value → Memory.State →
    runtime.Trace → Value → Memory.State → Prop

/-- A rule of `rules` read at `externalUnion runtime added` is a rule read at `runtime`. -/
def Transported (rules : Rules) : Prop :=
  ∀ {runtime : Runtime.Interface}
    {added :
      Clight.ExternalFunction → List Value → Memory.State →
        runtime.Trace → Value → Memory.State → Prop}
    {external : Clight.ExternalFunction}
    {arguments : List Value}
    {memory : Memory.State}
    {trace : (externalUnion runtime added).Trace}
    {result : Value}
    {finalMemory : Memory.State},
    rules (externalUnion runtime added) external arguments memory trace result finalMemory →
      rules runtime external arguments memory trace result finalMemory

/-- Every rule of `rules`, read at the trace type of `runtime`, is an external call of
`runtime`. -/
structure Includes (rules : Rules) (runtime : Runtime.Interface) : Prop where
  call :
    ∀ {external : Clight.ExternalFunction}
      {arguments : List Value}
      {memory : Memory.State}
      {trace : runtime.Trace}
      {result : Value}
      {finalMemory : Memory.State},
      rules runtime external arguments memory trace result finalMemory →
        runtime.externalCall external arguments memory trace result finalMemory

/-- Extending `base` by transported rules gives an interface that includes them. -/
theorem includes_externalUnion
    {rules : Rules}
    (transported : Transported rules)
    (base : Runtime.Interface) :
    Includes rules (externalUnion base (rules base)) :=
  ⟨fun call => Or.inr (transported call)⟩

/-- Adding further rules to a runtime keeps the transported rules it includes. -/
theorem Includes.lift
    {rules : Rules}
    (transported : Transported rules)
    {runtime : Runtime.Interface}
    (includes : Includes rules runtime)
    (added :
      Clight.ExternalFunction → List Value → Memory.State →
        runtime.Trace → Value → Memory.State → Prop) :
    Includes rules (externalUnion runtime added) :=
  ⟨fun call => Or.inl (includes.call (transported call))⟩

/-- Extending a runtime by rules it includes gives back the same runtime. -/
theorem Includes.externalUnion_eq
    {rules : Rules}
    {runtime : Runtime.Interface}
    (includes : Includes rules runtime) :
    externalUnion runtime (rules runtime) = runtime :=
  externalUnion_eq_of_included includes.call

end CertiLean.CompCert.V318.Concrete.Runtime

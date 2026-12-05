/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Data.GeneratedClosures
import LeanCodegen.Simulation.Main.RuntimeExtension

/-!
# Nested applications of closures: the tower of application layers

`ClosureApplicationRuntimeLayer.extend program base` adds the rules of `lean_apply_1`
(`src/runtime/apply.cpp`, `ClosureApplicationRuntimeLayer.Call`) over `base`, and the callee of a
rule runs in `clightModel program base`, so over the dispatcher a callee cannot apply a closure
itself. This module stacks the layer, so that applications nest:

* `ClosureApplicationRuntimeLayer.towerCall`, `ClosureApplicationRuntimeLayer.tower program base
  n`: `n` application layers over `base`, over the traces of `base`; level `n + 1` is `extend
  program` of level `n` (by definition), so a callee at level `n + 1` runs at level `n`;
* `ClosureApplicationRuntimeLayer.Call.lift`: a rule over `base` is a rule over `extend program
  base` (the callee's run lifts, `Steps.ofRuntimeExtension`);
* `ClosureApplicationRuntimeLayer.applyCall_tower`: when `base` has no rule for `lean_apply_1`,
  every call of `lean_apply_1` at level `n + 1` is a rule over level `n`;
* `ClosureApplicationRuntimeLayer.externalsFunctional_tower`: then the calls of every level are
  functional (`ClosureApplicationRuntimeLayer.Call.functional` at each level, by induction), the
  premise of level (3) that `Tactic.Header.totalCorrect_of_computes_applyCalleesCheck_tower` takes
  at the dispatcher.

Claim level: facts of the runtime model, no claim about a source function.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

variable {program : CheckedProgram} {base : Runtime.Interface}

/-- The external calls of `n` application layers over `base`, over the traces of `base`: those of
`base` at `0`, and at `n + 1` those of level `n` and the rules of `lean_apply_1` over level `n`
(`Call`), whose callees run at level `n` (a definition of the runtime model, no claim level). -/
def towerCall (program : CheckedProgram) (base : Runtime.Interface) :
    Nat → Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
      Memory.State → Prop
  | 0 => base.externalCall
  | n + 1 => fun external arguments memory trace result finalMemory =>
      towerCall program base n external arguments memory trace result finalMemory ∨
        Call program (base.withExternalCall (towerCall program base n)) external arguments memory
          trace result finalMemory

/-- `n` application layers over `base`: `base` with the calls `towerCall program base n`, so level
`n + 1` is `extend program` of level `n` (by definition) and up to `n` applications of
`lean_apply_1` nest (a definition of the runtime model, no claim level). -/
def tower (program : CheckedProgram) (base : Runtime.Interface) (n : Nat) : Runtime.Interface :=
  base.withExternalCall (towerCall program base n)

/-- **A rule over `base` is a rule over `extend program base`**: the callee's run in
`clightModel program base` is a run in `clightModel program (extend program base)`, whose external
calls contain those of `base` (`Steps.ofRuntimeExtension`); the other premises do not depend on
the runtime (a runtime-model fact, no claim level). -/
theorem Call.lift {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (call : Call program base external arguments memory trace result finalMemory) :
    Call program (extend program base) external arguments memory trace result finalMemory := by
  cases call with
  | exclusive external_eq arguments_eq call lookup type run silent trace_eq release =>
    exact .exclusive external_eq arguments_eq call lookup type
      (Steps.ofRuntimeExtension (base := base) (externalCall := (extend program base).externalCall)
        (fun h => Or.inl h) run) silent trace_eq release
  | shared external_eq arguments_eq direct countRead notExclusive arityRead fixedCountRead
      calleeRead loads increments lookup type run silent trace_eq release =>
    exact .shared external_eq arguments_eq direct countRead notExclusive arityRead fixedCountRead
      calleeRead loads increments lookup type
      (Steps.ofRuntimeExtension (base := base) (externalCall := (extend program base).externalCall)
        (fun h => Or.inl h) run) silent trace_eq release

/-- **The applications of the tower are rules one level down.** When `base` has no transition for
`lean_apply_1`, every call of `lean_apply_1` at level `n + 1` is a rule of
`Call program (tower program base n)`: at level 1 the call of `base` is excluded, and above it a
rule over level `n` lifts to level `n + 1` (`Call.lift`; a runtime-model fact, no claim level). -/
theorem applyCall_tower
    (excluded : ∀ {arguments : List Value} {memory : Memory.State} {trace : base.Trace}
      {result : Value} {finalMemory : Memory.State},
      ¬ base.externalCall (applyOneExternal LP64ClightContext.context) arguments memory trace
        result finalMemory) :
    ∀ (n : Nat) {arguments : List Value} {memory finalMemory : Memory.State}
      {trace : base.Trace} {result : Value},
      (tower program base (n + 1)).externalCall (applyOneExternal LP64ClightContext.context)
          arguments memory trace result finalMemory →
        Call program (tower program base n) (applyOneExternal LP64ClightContext.context)
          arguments memory trace result finalMemory
  | 0, _, _, _, _, _, call => Or.elim call (fun h => (excluded h).elim) id
  | n + 1, _, _, _, _, _, call =>
    Or.elim call (fun h => Call.lift (base := tower program base n) (applyCall_tower excluded n h))
      id

/-- **The calls of every level of the tower are functional.** When the calls of `E'` are
functional in `clightModel program base`, `base` has no transition for `lean_apply_1`, and at
every level the internal functions of `program` of a callee type (`calleeFunctionType`) are in a
set `S` closed under calls into `S` and into `E` (`ExternalCallsClosed`), where each member of `E`
is in `E'` or is `lean_apply_1`, then the calls of `E'` and of `lean_apply_1` are functional in
`clightModel program (tower program base n)` for every `n`: by induction on `n`, two calls at
level `n + 1` are calls of level `n` or rules over level `n` (`Call.functional` over the functional
calls of level `n`), a call of level `n` of `lean_apply_1` being a rule over level `n` as well
(`applyCall_tower`; a runtime-model fact, no claim level). -/
theorem externalsFunctional_tower {S : Clight.Function → Prop}
    {E E' : Clight.ExternalFunction → Prop} {callee : Clight.Expr → Bool}
    (closed : ∀ n, ClightSemantics.ExternalCallsClosed (clightModel program (tower program base n))
      (Laws.Clight1FunctionEntry program (tower program base n)) S E callee)
    (sub : ∀ {external}, E external →
      E' external ∨ external = applyOneExternal LP64ClightContext.context)
    (callees : ∀ n {value : Value} {function : Clight.Function} {arity : Nat},
      (clightModel program (tower program base n)).findFunction value =
          some (.internal function) →
        ClightSemantics.functionType function = calleeFunctionType arity → S function)
    (baseFunctional : ClightSemantics.ExternalsFunctional (clightModel program base) E')
    (excluded : ∀ {arguments : List Value} {memory : Memory.State} {trace : base.Trace}
      {result : Value} {finalMemory : Memory.State},
      ¬ base.externalCall (applyOneExternal LP64ClightContext.context) arguments memory trace
        result finalMemory) :
    ∀ n, ClightSemantics.ExternalsFunctional (clightModel program (tower program base n))
      (fun external => E' external ∨ external = applyOneExternal LP64ClightContext.context)
  | 0 => by
    intro payload h h'
    rcases payload with payload | rfl
    · exact baseFunctional payload h h'
    · exact (excluded h).elim
  | n + 1 => by
    have external_of : ∀ {runtime : Runtime.Interface} {external : Clight.ExternalFunction}
        {arguments : List Value} {memory : Memory.State} {trace : runtime.Trace} {result : Value}
        {finalMemory : Memory.State},
        Call program runtime external arguments memory trace result finalMemory →
          external = applyOneExternal LP64ClightContext.context := by
      intro _ _ _ _ _ _ _ call
      cases call <;> assumption
    have functional : ClightSemantics.ExternalsFunctional
        (clightModel program (tower program base n)) E := fun payload h h' =>
      externalsFunctional_tower closed sub callees baseFunctional excluded n (sub payload) h h'
    intro payload h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact externalsFunctional_tower closed sub callees baseFunctional excluded n payload h h'
    · obtain rfl := external_of h'
      exact Call.functional (closed n) functional (callees n)
        (applyCall_tower excluded n (Or.inl h)) h'
    · obtain rfl := external_of h
      exact Call.functional (closed n) functional (callees n) h
        (applyCall_tower excluded n (Or.inl h'))
    · exact Call.functional (closed n) functional (callees n) h h'

end LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer

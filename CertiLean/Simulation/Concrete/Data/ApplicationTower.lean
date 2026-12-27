/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.GeneratedClosures
public import CertiLean.Simulation.Concrete.Layers.ClosureSelf
public import CertiLean.Simulation.Main.RuntimeExtension

/-!
# Nested applications of closures: the tower of application layers

`ClosureApplicationRuntimeLayer.extend program base` adds the rules of `lean_apply_n`
(`src/runtime/apply.cpp`, `ClosureApplicationRuntimeLayer.Call`) over `base`, and the callee of a
rule runs in `clightModel program base`, so over the dispatcher a callee cannot apply a closure
itself. This module stacks the layer, so that applications nest:

* `ClosureApplicationRuntimeLayer.towerCall`, `ClosureApplicationRuntimeLayer.tower program base
  n`: `n` application layers over `base`, over the traces of `base`; level `n + 1` is `extend
  program` of level `n` (by definition), so a callee at level `n + 1` runs at level `n`;
* `ClosureApplicationRuntimeLayer.Call.lift`: a rule over `base` is a rule over `extend program
  base` (the callee's run lifts, `Steps.ofRuntimeExtension`);
* `ClosureApplicationRuntimeLayer.applyCall_tower`: when `base` has no rule for `lean_apply_n` at
  any fixed arity, every call of `lean_apply_n` at level `n + 1` is a rule over level `n`;
* `ClosureApplicationRuntimeLayer.externalsFunctional_tower`: then the calls of every level are
  functional (`ClosureApplicationRuntimeLayer.Call.functional` at each level, by induction), the
  premise of total correctness that `Tactic.Header.totalCorrect_of_computes_applyCalleesCheck_tower` takes
  at the dispatcher.

Proof scope: facts of the runtime model, no claim about a source function.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

variable {program : CheckedProgram} {base : Runtime.Interface}

/-- The external calls of `n` application layers over `base`, over the traces of `base`: those of
`base` at `0`, and at `n + 1` those of level `n` and the rules of `lean_apply_n` over level `n`
(`Call`), whose callees run at level `n` (a definition of the runtime model, no compilation claim). -/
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
`lean_apply_n` nest (a definition of the runtime model, no compilation claim). -/
def tower (program : CheckedProgram) (base : Runtime.Interface) (n : Nat) : Runtime.Interface :=
  base.withExternalCall (towerCall program base n)

/-- Extending the available external calls preserves a closure application because its callee
still has the same execution. -/
theorem Call.mono {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (call : Call program base external arguments memory trace result finalMemory)
    {other : Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
        Memory.State → Prop}
    (sub : ∀ {e a m t v later}, base.externalCall e a m t v later → other e a m t v later) :
    Call program (base.withExternalCall other) external arguments memory trace result finalMemory := by
  cases call with
  | exclusive external_eq arguments_eq length_eq call release lookup type run silent trace_eq =>
    exact .exclusive external_eq arguments_eq length_eq call release lookup type
      (Steps.ofRuntimeExtension (base := base) (externalCall := other) sub run) silent trace_eq
  | shared external_eq arguments_eq length_eq direct countRead notExclusive tagRead arityRead
      fixedCountRead calleeRead loads increments release lookup type run silent trace_eq =>
    exact .shared external_eq arguments_eq length_eq direct countRead notExclusive tagRead
      arityRead fixedCountRead calleeRead loads increments release lookup type
      (Steps.ofRuntimeExtension (base := base) (externalCall := other) sub run) silent trace_eq

/-- **A rule over `base` is a rule over `extend program base`**: the callee's run in
`clightModel program base` is a run in `clightModel program (extend program base)`, whose external
calls contain those of `base` (`Steps.ofRuntimeExtension`); the other premises do not depend on
the runtime (a runtime-model fact, no compilation claim). -/
theorem Call.lift {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (call : Call program base external arguments memory trace result finalMemory) :
    Call program (extend program base) external arguments memory trace result finalMemory :=
  call.mono (other := (extend program base).externalCall) fun h => Or.inl h

/-- Extend the calls of any base as little as possible so the closure-depth premise is
satisfied. The original trace type and the original calls are preserved. -/
theorem exists_closed_runtime (program : CheckedProgram) (base : Runtime.Interface) :
    ∃ calls : Clight.ExternalFunction → List Value → Memory.State → base.Trace →
        Value → Memory.State → Prop,
      (∀ e a m t v later, base.externalCall e a m t v later → calls e a m t v later) ∧
      (∀ depth, closureRuntime program (base.withExternalCall calls) depth =
        base.withExternalCall calls) ∧
      ∀ other : Clight.ExternalFunction → List Value → Memory.State → base.Trace →
        Value → Memory.State → Prop,
      (∀ e a m t v later, base.externalCall e a m t v later → other e a m t v later) →
      (∀ e a m t v later, Call program (base.withExternalCall other) e a m t v later →
        other e a m t v later) →
        ∀ e a m t v later, calls e a m t v later → other e a m t v later := by
  let calls := fun external arguments memory trace result later =>
    ∀ other : Clight.ExternalFunction → List Value → Memory.State → base.Trace →
        Value → Memory.State → Prop,
      (∀ e a m t v later, base.externalCall e a m t v later → other e a m t v later) →
      (∀ e a m t v later, Call program (base.withExternalCall other) e a m t v later →
        other e a m t v later) →
      other external arguments memory trace result later
  refine ⟨calls, fun _ _ _ _ _ _ call _ sub _ => sub _ _ _ _ _ _ call,
    closureRuntime_eq_self ?_, fun _ sub closed _ _ _ _ _ _ call => call _ sub closed⟩
  intro external arguments memory trace result later call other sub closed
  apply closed external arguments memory trace result later
  have incl : ∀ {e a m t v m'}, calls e a m t v m' → other e a m t v m' :=
    fun h => h other sub closed
  exact call.mono (other := other) incl

/-- **The applications of the tower are rules one level down.** When `base` has no transition for
`lean_apply_n` at any fixed arity (`ApplyPayload`), every call of `lean_apply_n` at level `n + 1`
is a rule of `Call program (tower program base n)`: by compiler IR → C refinement the call of `base` is excluded, and
above it a rule over level `n` lifts to level `n + 1` (`Call.lift`; a runtime-model fact, no claim
level). -/
theorem applyCall_tower
    (excluded : ∀ {external : Clight.ExternalFunction} {arguments : List Value}
      {memory : Memory.State} {trace : base.Trace} {result : Value} {finalMemory : Memory.State},
      ApplyPayload external →
        ¬ base.externalCall external arguments memory trace result finalMemory) :
    ∀ (n : Nat) {external : Clight.ExternalFunction} {arguments : List Value}
      {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value},
      ApplyPayload external →
      (tower program base (n + 1)).externalCall external arguments memory trace result
          finalMemory →
        Call program (tower program base n) external arguments memory trace result finalMemory
  | 0, _, _, _, _, _, _, payload, call => Or.elim call (fun h => (excluded payload h).elim) id
  | n + 1, _, _, _, _, _, _, payload, call =>
    Or.elim call
      (fun h => Call.lift (base := tower program base n) (applyCall_tower excluded n payload h))
      id

/-- **The calls of every level of the tower are functional.** When the calls of `E'` are
functional in `clightModel program base`, `base` has no transition for `lean_apply_n` at any
fixed arity (`ApplyPayload`), and at every level the internal functions of `program` of a callee
type (`calleeFunctionType`) are in a set `S` closed under calls into `S` and into `E`
(`ExternalCallsClosed`), where each member of `E` is in `E'` or is `lean_apply_n` at a fixed
arity, then the calls of `E'` and of every `lean_apply_n` are functional in
`clightModel program (tower program base n)` for every `n`: by induction on `n`, two calls at
level `n + 1` are calls of level `n` or rules over level `n` (`Call.functional` over the functional
calls of level `n`), a call of level `n` of `lean_apply_n` being a rule over level `n` as well
(`applyCall_tower`; a runtime-model fact, no compilation claim). -/
theorem externalsFunctional_tower {S : Clight.Function → Prop}
    {E E' : Clight.ExternalFunction → Prop} {callee : Clight.Expr → Bool}
    (closed : ∀ n, ClightSemantics.ExternalCallsClosed (clightModel program (tower program base n))
      (Laws.Clight1FunctionEntry program (tower program base n)) S E callee)
    (sub : ∀ {external}, E external → E' external ∨ ApplyPayload external)
    (callees : ∀ n {value : Value} {function : Clight.Function} {arity : Nat},
      (clightModel program (tower program base n)).findFunction value =
          some (.internal function) →
        ClightSemantics.functionType function = calleeFunctionType arity → S function)
    (baseFunctional : ClightSemantics.ExternalsFunctional (clightModel program base) E')
    (excluded : ∀ {external : Clight.ExternalFunction} {arguments : List Value}
      {memory : Memory.State} {trace : base.Trace} {result : Value} {finalMemory : Memory.State},
      ApplyPayload external →
        ¬ base.externalCall external arguments memory trace result finalMemory) :
    ∀ n, ClightSemantics.ExternalsFunctional (clightModel program (tower program base n))
      (fun external => E' external ∨ ApplyPayload external)
  | 0 => by
    intro payload h h'
    rcases payload with payload | payload
    · exact baseFunctional payload h h'
    · exact (excluded payload h).elim
  | n + 1 => by
    have functional : ClightSemantics.ExternalsFunctional
        (clightModel program (tower program base n)) E := fun payload h h' =>
      externalsFunctional_tower closed sub callees baseFunctional excluded n (sub payload) h h'
    intro payload h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact externalsFunctional_tower closed sub callees baseFunctional excluded n payload h h'
    · exact Call.functional (closed n) functional (callees n)
        (applyCall_tower excluded n h'.payload (Or.inl h)) h'
    · exact Call.functional (closed n) functional (callees n) h
        (applyCall_tower excluded n h.payload (Or.inl h'))
    · exact Call.functional (closed n) functional (callees n) h h'

end CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer

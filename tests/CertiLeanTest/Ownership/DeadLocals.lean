/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Ownership.DeadLocals

/-!
# A run that reads no dead local

`noCallPrims` is the modeled 64-bit runtime of `Source.Model.prims` with no call. Its let
primitives satisfy the observation laws (`noCallPrims_letObservation`), and so do its concrete
reference effects. `return_agreesOn_dead` applies `Exec.agreesOn_dead` to `return y` from two
states that differ only at the dead local `t`: the run from the first state gives a run from the
second one to the same value. This is one example; the theorem is the statement for every program.
`readsCode_readsIn` applies `ReadsIn.of_codeReadsOnly` to a join point, a `cases`, a jump, an
increment and a projection that read no `t`; again one example of a statement for every program.
The last example instantiates `Primitives.LetObservation.closeCalls` and
`Source.Model.prims_letObservation`, which hold for every program, at the closed model of a
program `P` over the modeled externs.
-/

namespace CertiLeanTest.Ownership.DeadLocals

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime

/-- The modeled runtime of `Source.Model.prims` with no call. -/
def noCallPrims : Primitives := { Source.Model.prims with call := fun _ _ _ _ _ => False }

/-- The let primitives of `noCallPrims` observe agreeing states: the literal, boxing and unboxing
relations are the concrete ones, and the call, partial and closure applications, `reset` and
`reuse` are empty. -/
theorem noCallPrims_letObservation : noCallPrims.LetObservation where
  literal := LiteralEvaluation.observes _
  call _ _ _ _ _ _ _ _ hcall := False.elim hcall
  partialApply _ _ _ _ _ _ _ _ hpartial := False.elim hpartial
  applyClosure _ _ _ _ _ _ _ _ happly := False.elim happly
  reset _ _ _ _ _ _ _ _ hreset := False.elim hreset
  reuse _ _ _ _ _ _ _ _ _ _ hreuse := False.elim hreuse
  box := BoxEvaluation.observes _
  unbox := UnboxEvaluation.observes _

/-- The returned local `y`. -/
def yId : FVarId := ⟨`y⟩

/-- The dead local `t`. -/
def tId : FVarId := ⟨`t⟩

/-- Every local but `t` is live. -/
def live (fvarId : FVarId) : Prop := fvarId.name ≠ tId.name

/-- `y` holds the tagged value 1 and `t` the tagged value 7. -/
def withDead : State := (State.empty.write yId (.tagged 1)).write tId (.tagged 7)

/-- `y` holds the tagged value 1 and `t` nothing. -/
def withoutDead : State := State.empty.write yId (.tagged 1)

/-- The two states agree on every local but `t`. -/
theorem withDead_agreesOn : State.AgreesOn live withDead withoutDead where
  heap_eq := rfl
  next_eq := rfl
  read_eq fvarId hlive := State.read_write_of_name_ne _ tId fvarId _ hlive

/-- `Exec.agreesOn_dead` at `return y` from `withDead` and `withoutDead`, with the concrete
reference effects and no join point: the run that returns `.tagged 1` from `withDead` gives a
run from `withoutDead` that returns `.tagged 1` in a state that agrees on every local but `t`. -/
theorem return_agreesOn_dead :
    ∃ result, Exec (model noCallPrims.withConcreteReferenceEffects) JoinEnv.empty withoutDead
      (.return yId) result ∧
      ExecResult.AgreesOn live
        (ExecResult.returned (rt := model noCallPrims.withConcreteReferenceEffects)
          (.tagged 1) withDead) result :=
  Exec.agreesOn_dead (jumps := fun _ => False)
    noCallPrims_letObservation.withConcreteReferenceEffects
    (Primitives.withConcreteReferenceEffects_observation noCallPrims)
    (.return rfl) (fun _ _ hjump _ => False.elim hjump)
    (.return (show yId.name ≠ tId.name by decide)) withDead_agreesOn

/-- The join point `j`. -/
def jId : FVarId := ⟨`j⟩

/-- The projected local `z`. -/
def zId : FVarId := ⟨`z⟩

/-- `jp j := return y; cases y of false → jmp j y | _ → inc y; let z := proj[0] y; return z`. -/
def readsCode : Code .impure :=
  .jp ⟨jId, `j, #[], .const ``Nat [], .return yId⟩
    (.cases ⟨``Bool, .const ``Nat [], yId,
      #[.ctorAlt ⟨``Bool.false, 0, 0, 0, 0⟩ (.jmp jId #[.fvar yId]),
        .default (.inc yId 1 true false
          (.let ⟨zId, `z, .const ``Nat [], .oproj 0 yId⟩ (.return zId)))]⟩)

/-- `codeReadsOnly` accepts `readsCode` with `t` dead and `j` the only join point, so `readsCode`
reads no `t` and jumps only to `j` (`ReadsIn.of_codeReadsOnly`). -/
theorem readsCode_readsIn : ReadsIn live (fun j => j.name = jId.name) readsCode :=
  ReadsIn.of_codeReadsOnly (liveB := fun y => decide (y.name ≠ tId.name))
    (jumpsB := fun j => decide (j.name = jId.name)) (fun _ h => of_decide_eq_true h)
    (fun _ h => of_decide_eq_true h) (by decide)

/-- `codeReadsOnly` rejects `return t` with `t` dead. -/
example : codeReadsOnly (fun y => decide (y.name ≠ tId.name)) (fun _ => false)
    (.return tId) = false := by
  decide

/-- The closed model of a program over the modeled externs of `Source.Model.prims`, with the
concrete reference effects, satisfies the observation laws. -/
example (P : List (Decl .impure)) :
    ((Source.Model.prims.closeCalls P).withConcreteReferenceEffects).LetObservation :=
  (Source.Model.prims_letObservation.closeCalls P).withConcreteReferenceEffects

end CertiLeanTest.Ownership.DeadLocals

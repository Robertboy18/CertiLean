/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.DeleteReset
public import CertiLean.Source.Ownership.Values

/-!
# The checker's rule for `del`

The checker accepts `del x; next` when `x` holds a reset token, and checks `next` with `x` owned
without tokens. This module lifts that rule to the counted runs of every program.

* `DeleteObject.retains`: a deletion `DeleteObject value` of the value of a local `x` with
  `DeleteLive x` retains the objects (`State.Retains`): it erases at most the counted object that
  `x` names and changes no local and not the next address.
* `Exec.delete_checked`: from `Values` of the checker state and `RelOutside dead`, where the
  object of `x` is a counted constructor (`DeleteLive x`), a counted run of an accepted
  `del x; next` in the model with concrete reference effects and a logical run of it in
  `logicalModel` are runs of `next` from states where the checker accepts `next` and `Values`
  and `RelOutside dead` hold again.
* `Exec.delete_checked_logical`: the same with no counted run, from a counted deletion
  `DeleteObject` of the value of `x`: the logical run of an accepted `del x; next` is a run of
  `next`, `Values` and `RelOutside dead` hold at the state after the counted deletion, and every
  counted run of `next` from it is a counted run of `del x; next`.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean

/-- A deletion of the value of a local `x` with `DeleteLive x` retains the objects: the erased
object, if any, is the one `x` names, which has a count. -/
theorem DeleteObject.retains {x : FVarId} {value : Value} {state state' : State}
    (hread : state.read x = some value) (hlive : DeleteLive x state)
    (hdelete : DeleteObject value state state') : state.Retains state' := by
  cases hdelete with
  | tagged => exact State.Retains.refl _
  | scalar => exact State.Retains.refl _
  | heap hlookup => exact State.retains_eraseObject hlookup (hlive hread hlookup).1

end CertiLean.Runtime

namespace CertiLean

open Lean Lean.Compiler.LCNF Source.Ownership Source.Ownership.Invariant CertiLean.Runtime

/-- The checker accepts `del x; next` with `fuel + 1` only when `x` has a record `var` in the
checker state and the checker accepts `next` with `fuel` with `x` owned without tokens. -/
theorem Source.Ownership.Invariant.checkCodeWithFuel_delete {fuel : Nat} {ctx : Ctx}
    {checked : Source.Ownership.State} {x : FVarId} {next : Code .impure} {out : Out}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx checked (.del x next) = .ok out) :
    ∃ var : Var, Source.Ownership.State.get? checked x = some var ∧
      checkCodeWithFuel fuel ctx
        (Source.Ownership.State.set checked x { var with kind := .owned 0 }) next = .ok out := by
  simp only [checkCodeWithFuel] at hcheck
  obtain ⟨var, hlookup, hcheck⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp hcheck
  refine ⟨var, ?_, ?_⟩
  · unfold lookup at hlookup
    split at hlookup
    · cases hlookup; assumption
    · cases hlookup
  · split at hcheck
    · exact hcheck
    · cases hcheck

/-- `Exec.delete_checked` with no counted run: from `Values` of the checker state,
`RelOutside dead`, `DeleteLive x` and a counted deletion `DeleteObject value` of the value of `x`
to `counted'`, a logical run of an accepted `del x; next` is a run of `next`, the checker accepts
`next` with `x` owned without tokens, `Values` of the new checker state and `RelOutside dead` hold
at `counted'`, and every counted run of `next` from `counted'` is a counted run of `del x; next`
from `counted`. -/
theorem Exec.delete_checked_logical {primitives logicalPrimitives : Primitives}
    {byteOrder : ByteOrder} {ctx : Ctx} {checked : Source.Ownership.State} {out : Out}
    {joins logicalJoins : JoinEnv} {fuel : Nat} {x : FVarId} {next : Code .impure}
    {dead : List Name} {logical counted counted' : Runtime.State} {value : Value}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx checked (.del x next) = .ok out)
    (hvalues : Values byteOrder checked logical counted)
    (hrel : RelOutside dead logical counted) (hlive : DeleteLive x counted)
    (hread : counted.read x = some value) (hdelete : DeleteObject value counted counted')
    (hlogical : Exec (logicalModel logicalPrimitives) logicalJoins logical (.del x next)
      logicalResult) :
    ∃ var : Var,
      Source.Ownership.State.get? checked x = some var ∧
      checkCodeWithFuel fuel ctx
        (Source.Ownership.State.set checked x { var with kind := .owned 0 }) next = .ok out ∧
      Values byteOrder (Source.Ownership.State.set checked x { var with kind := .owned 0 }) logical
        counted' ∧
      RelOutside dead logical counted' ∧
      Exec (logicalModel logicalPrimitives) logicalJoins logical next logicalResult ∧
      ∀ {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
        Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted' next result →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted (.del x next)
          result := by
  obtain ⟨var, hget, hnext⟩ := checkCodeWithFuel_delete hcheck
  obtain ⟨_, logical', _, hghost, hlogicalNext⟩ := (Exec.delete_iff _ _ _ _ _ _).mp hlogical
  change logical' = logical at hghost
  subst hghost
  exact ⟨var, hget, hnext,
    (hvalues.retains (DeleteObject.retains hread hlive hdelete)).setKind hget rfl,
    hrel.deleteObject hdelete, hlogicalNext,
    fun hrun => (Exec.delete_iff _ _ _ _ _ _).mpr ⟨value, counted', hread, hdelete, hrun⟩⟩

/-- `del x; next` accepted by the checker (`checkCodeWithFuel`), for every program: `x` has a
record `var` in the checker state and the checker accepts `next` with `x` owned without tokens.
From `Values` of the checker state, `RelOutside dead` and `DeleteLive x`, a counted run in the
model with concrete reference effects, which deletes by `DeleteObject`, and a logical run in
`logicalModel`, whose deletion is ghost, are runs of `next` from states where `Values` of the
new checker state and `RelOutside dead` hold (`DeleteObject.retains`, `Values.setKind`,
`RelOutside.deleteObject`). -/
theorem Exec.delete_checked {primitives logicalPrimitives : Primitives} {byteOrder : ByteOrder}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out} {joins logicalJoins : JoinEnv}
    {fuel : Nat} {x : FVarId} {next : Code .impure} {dead : List Name}
    {logical counted : Runtime.State}
    {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx checked (.del x next) = .ok out)
    (hvalues : Values byteOrder checked logical counted)
    (hrel : RelOutside dead logical counted) (hlive : DeleteLive x counted)
    (hexec : Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted
      (.del x next) result)
    (hlogical : Exec (logicalModel logicalPrimitives) logicalJoins logical (.del x next)
      logicalResult) :
    ∃ (var : Var) (counted' : Runtime.State),
      Source.Ownership.State.get? checked x = some var ∧
      checkCodeWithFuel fuel ctx (Source.Ownership.State.set checked x { var with kind := .owned 0 })
        next = .ok out ∧
      Values byteOrder (Source.Ownership.State.set checked x { var with kind := .owned 0 }) logical
        counted' ∧
      RelOutside dead logical counted' ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted' next result ∧
      Exec (logicalModel logicalPrimitives) logicalJoins logical next logicalResult := by
  obtain ⟨value, counted', hread, hdelete, hrun⟩ := (Exec.delete_iff _ _ _ _ _ _).mp hexec
  obtain ⟨var, hget, hnext, hvalues', hrel', hlogicalNext, -⟩ :=
    Exec.delete_checked_logical (primitives := primitives) (joins := joins) hcheck hvalues hrel
      hlive hread hdelete hlogical
  exact ⟨var, counted', hget, hnext, hvalues', hrel', hrun, hlogicalNext⟩

end CertiLean

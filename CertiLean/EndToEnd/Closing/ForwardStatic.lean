/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Read
public import CertiLean.EndToEnd.Closing.Ground.Run

/-!
# Initializers forwarding a ground static through an erased-argument helper

The source execution needs only a persistent stored value. It returns that value and restores
the caller's state. The helper neither invokes the stored value nor examines its payload.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- A helper call on one erased argument whose result is returned directly. -/
def forwardErased? : Code .impure → Option Name
  | .let ⟨bound, _, _, .fap name arguments _⟩ (.return result) =>
    match arguments.toList with
    | [.erased] => if bound.name = result.name then some name else none
    | _ => none
  | _ => none

/-- A persistent cell can be read directly or through the compiler's
persistent increment. Neither path changes the caller's state. -/
theorem readStored {globals : GlobalInfo} {P : List (Decl .impure)}
    {stored : Name → Option SourceValue} {name : Name}
    {code : Code .impure} (read : readReturn? code = some name)
    {state : CertiLean.Runtime.State} {value : SourceValue}
    (found : stored name = some value) (persistent : state.Persistent value) :
    ∃ final : CertiLean.Runtime.State,
      Exec (CertiLean.Runtime.model
        ((Source.Model.prims.withWarmCells stored).closeCallsAt globals P))
          .empty state code (.returned value final) ∧
      Source.Model.leave state final = state := by
  have call :
      (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells stored).closeCallsAt globals P)).call
        name [] state state value := by
    apply Source.closedCall_prim
    rw [CertiLean.Runtime.Primitives.withWarmCells_call_stored found]
    exact .read found persistent
  unfold readReturn? at read
  split at read
  · rename_i bound _ _ callee arguments _ result
    simp only [Array.isEmpty_iff, Option.ite_none_right_eq_some, Option.some.injEq] at read
    obtain ⟨⟨rfl, same⟩, rfl⟩ := read
    exact ⟨state.write bound value,
      .letStep (.fullApply .nil call) (.return (read_write_of_name_eq same)), rfl⟩
  · rename_i bound _ _ callee arguments _ increased _ _ result
    simp only [Array.isEmpty_iff, Option.ite_none_right_eq_some, Option.some.injEq] at read
    obtain ⟨⟨rfl, increasedSame, same⟩, rfl⟩ := read
    exact ⟨state.write bound value,
      .letStep (.fullApply .nil call)
        (.increment (read_write_of_name_eq increasedSame.symm)
          (CertiLean.Runtime.Increment.persistent value _ _ _)
          (.return (read_write_of_name_eq same))), rfl⟩
  · cases read

/-- The initializer runs to the stored object without allocating or modifying the heap. -/
theorem forwardErased?_run {globals : GlobalInfo} {P : List (Decl .impure)}
    {stored : Name → Option SourceValue} {name : Name}
    {code : Code .impure} {helper : Decl .impure}
    (forward : forwardErased? code = some helper.name)
    (member : helper ∈ P) {body : Code .impure} (bodyEq : helper.value = .code body)
    {parameter : Param .impure} (params : helper.params.toList = [parameter])
    (read : readReturn? body = some name)
    {state : CertiLean.Runtime.State} {value : SourceValue}
    (found : stored name = some value) (persistent : state.Persistent value) :
    ∃ final : CertiLean.Runtime.State,
      Exec (CertiLean.Runtime.model
        ((Source.Model.prims.withWarmCells stored).closeCallsAt globals P))
          .empty (Source.Model.enter state) code (.returned value final) ∧
      Source.Model.leave state final = state := by
  let entry := Source.Model.enter state
  let bound := (Source.Model.enter entry).write parameter.fvarId .erased
  obtain ⟨after, run, restored⟩ := readStored (globals := globals) (P := P)
    (state := bound) read found persistent
  have called :
      (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells stored).closeCallsAt globals P)).call
        helper.name [.erased] entry entry value := by
    have same : Source.Model.leave entry after = entry :=
      by have h := congrArg (Source.Model.leave entry) restored; exact h
    have result := Source.closedCall_body (rt := CertiLean.Runtime.model
      ((Source.Model.prims.withWarmCells stored).withPartialApply globals))
      (s := entry) (s₀ := bound) (vs := [.erased]) (leave := Source.Model.leave)
      (enter := Source.Model.enter) (prim := (Source.Model.prims.withWarmCells stored).call)
      member bodyEq (by rw [params]; rfl) run
    rw [same] at result
    exact result
  unfold forwardErased? at forward
  split at forward
  · rename_i x _ _ callee args _ result
    split at forward
    · rename_i erased
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at forward
      obtain ⟨same, rfl⟩ := forward
      refine ⟨entry.write x value, .letStep (.fullApply ?_ called)
        (.return (read_write_of_name_eq same)), rfl⟩
      rw [erased]
      exact .cons .erased .nil
    · contradiction
  · contradiction

end CertiLean.EndToEnd.Closing

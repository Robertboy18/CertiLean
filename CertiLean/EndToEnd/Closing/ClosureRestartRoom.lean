/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureTailsHeader
import CertiLean.Simulation.Concrete.Heap.CoveredRunBound
import CertiLean.Source.Ownership.Enter

/-!
# Deriving restart room from closure results

A run in `SelfTailCallsFrom` may start with arbitrary counts. A closure
application can establish the needed room without any bound on those counts.
The checker tracks the guaranteed room after each application, subtracts
increments, and checks it at every full call. It forgets the bound across
unknown effects. Its fuel bounds syntax depth, never the number of restarts.
-/

namespace CertiLean.EndToEnd.Closing

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Ownership.Invariant

/-- A postcondition on successful closure applications, independent of the loop
and the steps before an application. -/
def ApplicationsReturnRoom (room : Nat)
    (applyClosure : Runtime.Value → List Runtime.Value → Runtime.State →
      Runtime.State → Runtime.Value → Prop) : Prop :=
  ∀ ⦃fn values state later result⦄, applyClosure fn values state later result →
    CountsFit room later

/-- It suffices to establish the bound at the callee return, before the
closure is erased (exclusive) or released (shared). -/
theorem ApplicationsReturnRoom.of_calls {room : Nat}
    {call : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop}
    (returns : ∀ ⦃name values state later result⦄,
      call name values state later result → CountsFit room later) :
    ApplicationsReturnRoom room (MatchedApplyClosure call) := by
  intro _ _ _ _ _ applied
  rcases applied with ⟨exclusive, _⟩ | ⟨shared, _⟩
  · obtain ⟨address, _, _, _, _, _, _, _, _, _, _, called, rfl⟩ := exclusive
    exact (returns called).eraseObject address
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, called, release⟩ := shared
    exact (returns called).release release

namespace RestartRoom

/-- A known lower bound on the remaining room, or no information. -/
def Holds (available : Option Nat) (state : Runtime.State) : Prop :=
  ∀ n, available = some n → CountsFit n state

/-- Only full calls need to enter with the restart budget. -/
def allowed (room : Nat) (available : Option Nat) : LetValue .impure → Bool
  | .fap .. => available.any fun n => room ≤ n
  | _ => true

/-- Applications establish a budget. Reads keep it. Other effects forget it. -/
def afterLet (budget : Nat) (available : Option Nat) : LetValue .impure → Option Nat
  | .fvar .. => some budget
  -- A fresh constructor starts at one. Cap the bound for its counter.
  | .ctor .. => available.map fun n => min n (2 ^ 31 - 2)
  | .erased | .oproj .. | .uproj .. | .sproj .. | .unbox .. => available
  | _ => none

/-- An increment may use up the guarantee. Even zero room is a fact, so
an increment past the bound leaves no guarantee at all. -/
def spend (available : Option Nat) (count : Nat) : Option Nat :=
  available.bind fun n => if count ≤ n then some (n - count) else none

/-- The check starts with no information and visits all branches. -/
def check (room budget : Nat) : Nat → Option Nat → Code .impure → Bool
  | 0, _, _ => false
  | fuel + 1, available, .let d k =>
    allowed room available d.value && check room budget fuel (afterLet budget available d.value) k
  | fuel + 1, available, .inc _ count _ _ k =>
    check room budget fuel (spend available count) k
  | fuel + 1, available, .dec _ count _ persistent _ k =>
    check room budget fuel (if count == 1 && !persistent then available else none) k
  | fuel + 1, available, .cases cs =>
    cs.alts.toList.all fun a => check room budget fuel available a.getCode
  | _ + 1, _, .return _ | _ + 1, _, .unreach _ => true
  | _ + 1, _, _ => false

variable {applyClosure : Runtime.Value → List Runtime.Value → Runtime.State →
    Runtime.State → Runtime.Value → Prop} {globals : GlobalInfo} {budget room : Nat}

private abbrev machine (applyClosure : Runtime.Value → List Runtime.Value → Runtime.State →
    Runtime.State → Runtime.Value → Prop) (globals : GlobalInfo) :=
  Runtime.model ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)

private theorem constructor_holds {available : Option Nat} {s t : Runtime.State}
    {v : Runtime.Value} {info : CtorInfo} {fields : List Runtime.Value}
    (held : Holds available s) (alloc : Runtime.ConstructorAllocation info fields s t v) :
    Holds (available.map fun n => min n (2 ^ 31 - 2)) t := by
  intro n found
  obtain ⟨bound, eq, rfl⟩ := Option.map_eq_some_iff.mp found
  have fits := (held bound eq).mono (Nat.min_le_left bound (2 ^ 31 - 2))
  unfold Runtime.ConstructorAllocation at alloc
  split at alloc
  · rw [alloc.1]
    exact fits
  · have equal : (s.allocateConstructor info fields).1 = t := congrArg Prod.fst alloc
    rw [← equal]
    exact fits.allocateConstructor (by omega) info fields

private theorem afterLet_holds (returns : ApplicationsReturnRoom budget applyClosure)
    {R : Source.CallRel (machine applyClosure globals)}
    {available : Option Nat} {s t : (Source.withCall (machine applyClosure globals) R).State}
    {value : (Source.withCall (machine applyClosure globals) R).Value}
    {ty : Expr} {lv : LetValue .impure}
    (held : Holds available s)
    (step : EvalLet (Source.withCall (machine applyClosure globals) R) s ty lv t value) :
    Holds (afterLet budget available lv) t := by
  intro n found
  cases step <;> simp only [afterLet, Option.some.injEq, reduceCtorEq] at found
  case closureApply _ _ applied =>
    subst n
    exact returns applied
  case constructor _ alloc => exact constructor_holds held alloc n found
  case erased => exact held n found
  case objectProjection _ read => cases read; exact held n found
  case usizeProjection _ read => cases read; exact held n found
  case scalarProjection _ read => cases read; exact held n found
  case unbox _ read => cases read <;> exact held n found

private theorem spend_holds {available : Option Nat} {s t : Runtime.State}
    {v : Runtime.Value} {count : Nat} {checked persistent : Bool}
    (held : Holds available s) (step : Runtime.Increment v count checked persistent s t) :
    Holds (spend available count) t := by
  intro n found
  obtain ⟨bound, eq, rest⟩ := Option.bind_eq_some_iff.mp found
  split at rest
  · have same := Option.some.inj rest
    apply CountsFit.increment _ step
    exact (held bound eq).mono (by omega)
  · cases rest

private theorem dec_holds {available : Option Nat} {s t : Runtime.State}
    {v : Runtime.Value} {count : Nat} {checked persistent : Bool} {objects : Option Nat}
    (held : Holds available s)
    (step : Runtime.ReferenceDecrement v count checked persistent objects s t) :
    Holds (if count == 1 && !persistent then available else none) t := by
  intro n found
  split at found
  · next h =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨rfl, rfl⟩ := h
    cases objects with
    | none => exact (held n found).decrement step
    | some _ => exact (held n found).decrementKnown step
  · cases found

/-- Every full call in an accepted run meets the budget, including in
a selected alternative of a nested case split. -/
theorem restrict (returns : ApplicationsReturnRoom budget applyClosure)
    {R : Source.CallRel (machine applyClosure globals)}
    {J : JoinEnv} {s : (Source.withCall (machine applyClosure globals) R).State} {code : Code .impure}
    {res : ExecResult (Source.withCall (machine applyClosure globals) R)}
    (run : Exec (Source.withCall (machine applyClosure globals) R) J s code res)
    {fuel : Nat} {available : Option Nat} (held : Holds available s)
    (ok : check room budget fuel available code = true) :
    Exec (Source.withCall (machine applyClosure globals)
      fun name args s t v => R name args s t v ∧ HeapCountsFit room s.heap)
      J s code (Source.ExecResult.withCall (Source.withCall (machine applyClosure globals) R)
        (fun name args s t v => R name args s t v ∧ HeapCountsFit room s.heap) res) := by
  induction run generalizing fuel available <;> cases fuel <;>
    simp only [check, Bool.false_eq_true] at ok
  case letStep value _ ih _ =>
    simp only [Bool.and_eq_true] at ok
    have next := afterLet_holds returns held value
    refine .letStep (evalLet_restrict (rt := Source.withCall (machine applyClosure globals) R) (fun f args eq _ _ call => ⟨call, ?_⟩) value)
      (ih next ok.2)
    have allowedHere := ok.1
    rw [eq] at allowedHere
    cases available with
    | none => cases allowedHere
    | some n =>
      have enough : room ≤ n := by simpa [allowed] using allowedHere
      exact (held n rfl).mono enough
  case cases discr tag selected _ ih _ =>
    obtain ⟨alt, member, rfl⟩ := selectAlt?_mem selected
    exact .cases discr tag selected (ih held (List.all_eq_true.mp ok alt member))
  case increment read step _ ih _ => exact .increment read step (ih (spend_holds held step) ok)
  case decrement read step _ ih _ => exact .decrement read step (ih (dec_holds held step) ok)
  case «return» read _ => exact .return read
  case unreachable => exact .unreachable

end RestartRoom

/-- A checked bound on the increments after the last application, and the
postcondition of each application, suffice for every recursive restart. -/
theorem SelfTailCallsFrom.of_applicationRoom
    {applyClosure : Runtime.Value → List Runtime.Value → Runtime.State →
      Runtime.State → Runtime.Value → Prop}
    {globals : GlobalInfo} {declaration : Decl .impure} {body : Code .impure}
    {room budget fuel : Nat}
    (checked : RestartRoom.check room budget fuel none body = true)
    (returns : ApplicationsReturnRoom budget applyClosure) :
    SelfTailCallsFrom applyClosure globals declaration body (HeapCountsFit room) := by
  intro R _ _ _ _ _ _ _ _ _ run
  exact RestartRoom.restrict (available := none) returns run (fun _ no => nomatch no) checked

end CertiLean.EndToEnd.Closing

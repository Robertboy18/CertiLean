/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ArithmeticPairSource

/-!
# Continue after releasing an arithmetic intermediate

A second allocation can outlive the first. The checked decrement keeps
the caller's original frame and the newer allocation, with its numerical
value and reference count. The next statement runs in that same frame.
-/

@[expose] public section

namespace CertiLean.EmitC.ArithmeticChain

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open OwnedNumber

/-- A checked decrement and the remaining statements of the caller. -/
def releaseThen (dec middle : Clight.Ident) (tail : Clight.Statement) : Clight.Statement :=
  let callee := Clight.Expr.variable dec (.function [object] .void Clight.defaultCallingConvention)
  .sequence (.sequence .skip (.call none callee [.variable middle object])) tail

variable {A : Type} {e : Numbers.Codec A} {p : CheckedProgram} {d : DigitTable}
  {locals : LocalEnvironment (clightModel p (chosenBase p d.ghost))}
  {temps : TempEnvironment (clightModel p (chosenBase p d.ghost))}
  {fn : Clight.Function} {m initial first last : Memory.State} {xs : List Value}
  {dec middle result : Clight.Ident} {v w : Value} {r : A}

/-- The old result is fresh for the caller. The new result is fresh
even for the frame containing the old result. Thus releasing the old
one affects neither the original inputs nor the new one. -/
theorem resume {tail : Clight.Statement}
    (step : Stored p d locals m initial first last result w e r)
    (target : ExternalTarget p fn dec decrement [object] .void Clight.defaultCallingConvention)
    (entry : Laws.Clight1FunctionEntry p (chosenBase p d.ghost) fn xs m locals temps initial)
    (read : Reads p (chosenBase p d.ghost) locals last middle v)
    (owned : OwnedNumber.Fresh initial first v)
    (latest : TempEnvironment (clightModel p (chosenBase p d.ghost))) :
    let rt := chosenBase p d.ghost
    ∃ freed, Saved p d locals m first freed result w e r ∧
      (∀ {x y}, Reads p rt locals last x y → Reads p rt locals freed x y) ∧
      ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.executing fn (releaseThen dec middle tail) .stop locals latest last) tr
        (.executing fn tail .stop locals latest freed) := by
  let rt := chosenBase p d.ghost
  have live := owned.after step.next step.stable
  obtain ⟨freed, call, frontier, agrees⟩ := live.release p d
  have earlier : ∀ b, initial.validBlock b → last.AgreesAt freed b :=
    fun b valid => agrees _ (owned.different valid)
  have original := Memory.ActiveLocals.ofEntry entry
  have kept : m.PreservesExistingBlocks freed := by
    refine ⟨by rw [frontier]; exact step.frame.preserved.frontierMonotone, ?_⟩
    intro b valid
    exact (step.frame.preserved.agrees b valid).trans
      (earlier b (original.preserved.validBlock valid))
  have frame : Memory.ActiveLocals p rt locals m freed :=
    ⟨step.frame.allocated.ofAgreesAt frontier
      (fun found => earlier _ (original.allocated.blockValid found)), kept⟩
  have move : ∀ {x y}, Reads p rt locals last x y → Reads p rt locals freed x y := by
    rintro x y ⟨b, addr, load⟩
    refine ⟨b, addr, ?_⟩
    unfold Memory.dereference
    rw [← (earlier _ (original.allocated.blockValid addr)).dereferenceLocation]
    exact load
  have stable : ∀ b, ¬ first.validBlock b → last.validBlock b → last.AgreesAt freed b := by
    intro b new _
    apply agrees b
    intro eq
    subst v
    cases owned with
    | heap _ valid => exact new valid
  have next : last.nextBlock.toNat ≤ freed.nextBlock.toNat := by
    rw [frontier]
    exact Nat.le_refl _
  obtain ⟨_, src, get⟩ := read
  have eval : EvalExprList (clightModel p rt) locals latest last
      [.variable middle object] [object] [v] :=
    .cons (.lvalue (.local src) get) (live.canonical.cast_eq _) .nil
  exact ⟨freed, ⟨frame, Nat.le_trans step.next next, move step.read, step.fresh.after next stable,
      step.fresh.read step.value stable⟩, move, _, .cons .sequence <| .cons .sequence <|
    .cons .skipSequence <| (target.callSteps (entry.localAbsent target.absent) eval call).trans <|
    .cons .skipSequence (.refl _)⟩

end CertiLean.EmitC.ArithmeticChain

/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.OwnedCall

/-!
# Releasing the intermediate and returning the result

The actual caller evaluates the argument of the decrement from a local,
runs the external, reads the result local and frees the caller's frame.
Freshness at the two allocation frontiers separates the result, the
intermediate and the earlier locals without any disjointness assumptions
on the caller's parameters.
-/

@[expose] public section

namespace CertiLean.EmitC.OwnedNumber

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch

/-- The decrement followed by the final return. -/
def finish (dec middle result : Clight.Ident) : Clight.Statement :=
  let callee := Clight.Expr.variable dec
    (.function [object] .void Clight.defaultCallingConvention)
  .sequence (.sequence .skip (.call none callee [.variable middle object]))
    (.sequence .skip (.return (some (.variable result object))))

variable {A : Type} {e : Numbers.Codec A} {p : CheckedProgram} {d : DigitTable}
  {locals : LocalEnvironment (clightModel p (chosenBase p d.ghost))}
  {temps : TempEnvironment (clightModel p (chosenBase p d.ghost))}
  {fn : Clight.Function} {m initial first last : Memory.State}
  {xs : List Value} {dec middle result : Clight.Ident} {v w : Value} {r : A}

/-- The intermediate belongs to the first call. The second result uses
either a tagged word or a block allocated after the first call returned. -/
theorem Stored.finish
    (step : Stored p d locals m initial first last result w e r)
    (target : ExternalTarget p fn dec decrement [object] .void Clight.defaultCallingConvention)
    (ret : fn.returnType = object)
    (entry : Laws.Clight1FunctionEntry p (chosenBase p d.ghost) fn xs m locals temps initial)
    (read : Reads p (chosenBase p d.ghost) locals last middle v)
    (owned : Fresh initial first v) (next : initial.nextBlock.toNat ≤ first.nextBlock.toNat)
    (latest : TempEnvironment (clightModel p (chosenBase p d.ghost))) :
    let rt := chosenBase p d.ghost
    ∃ final tr, e.read d.ghost final w = some r ∧
      Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.executing fn (finish dec middle result) .stop locals latest last) tr
        (.returning w .stop final) := by
  let rt := chosenBase p d.ghost
  have live := owned.after step.next step.stable
  obtain ⟨freed, call, frontier, agrees⟩ := live.release p d
  have earlier : ∀ b, initial.validBlock b → last.AgreesAt freed b :=
    fun b valid => agrees _ (owned.different valid)
  have original := (Memory.ActiveLocals.ofEntry entry).allocated
  have frame := step.frame.allocated.ofAgreesAt frontier
    (fun found => earlier _ (original.blockValid found))
  obtain ⟨final, free⟩ := frame.freeLocalsExists
    (Memory.functionEntry_localBlocksInjective p rt entry)
  obtain ⟨_, src, get⟩ := read
  have eval : EvalExprList (clightModel p rt) locals latest last
      [.variable middle object] [object] [v] :=
    .cons (.lvalue (.local src) get) (live.canonical.cast_eq _) .nil
  obtain ⟨dest, dst, load⟩ := step.read
  have post : ∀ b, ¬ first.validBlock b → last.validBlock b → last.AgreesAt final b := by
    intro b fresh _
    refine (agrees b ?_).trans (Memory.State.freeList_agreesAt_of_blocks_ne ?_ free)
    · intro eq
      subst v
      cases owned with
      | heap _ valid => exact fresh valid
    · intro range member
      obtain ⟨_, _, found⟩ := localBlock_of_mem_blocksOfLocals member
      intro eq
      subst b
      exact fresh (Nat.lt_of_lt_of_le (original.blockValid found) next)
  have loaded : Memory.dereference object freed dest .zero .full w := by
    unfold Memory.dereference
    rw [← (earlier _ (original.blockValid dst)).dereferenceLocation]
    exact load
  refine ⟨final, _, step.fresh.read step.value post, .cons .sequence <| .cons .sequence <|
    .cons .skipSequence <| (target.callSteps (entry.localAbsent target.absent) eval call).trans <|
    .cons .skipSequence <| .cons .sequence <| .cons .skipSequence <|
    .single (.returnSome (.lvalue (.local dst) loaded) ?_ free)⟩
  rw [ret]
  exact step.fresh.canonical.cast_eq _

end CertiLean.EmitC.OwnedNumber

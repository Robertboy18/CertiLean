/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.RetainedRelease

/-!
# A retained result in the arithmetic caller

Follow the header return, the result assignment and the caller's decrement
in the same program, digit table, local frame and continuation.
-/

@[expose] public section

namespace CertiLean.EmitC.ArithmeticChain

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open OwnedNumber

variable {A : Type} {e : Numbers.Codec A} {p : CheckedProgram} {d : DigitTable}
  {locals : LocalEnvironment (clightModel p (chosenBase p d.ghost))}
  {temps : TempEnvironment (clightModel p (chosenBase p d.ghost))}
  {fn g : Clight.Function} {m initial t : Memory.State} {xs : List Value}
  {l : Layout} {b : Block} {y : Value} {a : A}

/-- The pointer is assigned to the second destination. Decrementing its
copy in the first local restores the original count and leaves a saved
result ready for one more arithmetic operation. -/
theorem retainedStep {tail : Clight.Statement}
    (op : NatRemainder.CallRetainsNat p (chosenBase p d.ghost) d.ghost g
      [.pointer b .zero, y] t (.pointer b .zero))
    (abi : fundefType (.internal g) = .function [object, object] object
      Clight.defaultCallingConvention)
    (site : Site p fn l.second g)
    (release : ExternalTarget p fn l.dec decrement [object] .void Clight.defaultCallingConvention)
    (ne : l.first.dst ≠ l.second.dst)
    (entry : Laws.Clight1FunctionEntry p (chosenBase p d.ghost) fn xs m locals temps initial)
    (stored : Stored p d locals m initial initial t l.first.dst (.pointer b .zero) e a)
    (latest : TempEnvironment (clightModel p (chosenBase p d.ghost)))
    (passed : EvalExprList (clightModel p (chosenBase p d.ghost)) locals latest t
      [.variable l.first.dst object, .variable l.other object] [object, object]
      [.pointer b .zero, y]) :
    let rt := chosenBase p d.ghost
    ∃ final, Saved p d locals m initial final l.second.dst (.pointer b .zero) e a ∧
      (∀ {x w}, x ≠ l.second.dst → Reads p rt locals t x w → Reads p rt locals final x w) ∧
      ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.executing fn (.sequence (instruction l.second l.first.dst l.other)
          (releaseThen l.dec l.first.dst tail)) .stop locals latest t) tr
        (.executing fn tail .stop locals (latest.set l.second.tmp (.pointer b .zero)) final) := by
  let rt := chosenBase p d.ghost
  obtain ⟨body, counted, exit, kept, retained, agrees, frontier, run⟩ := op
  obtain ⟨_, eq, inc⟩ := retained.2.1
  cases eq
  have owned := stored.fresh
  cases owned with | heap fresh valid header count writable =>
  have original := Memory.ActiveLocals.ofEntry entry
  have bodyFrame := stored.frame.afterCall kept
  have size : exit.nextBlock = body.nextBlock := frontier.trans inc.nextBlock_eq
  have before : ∀ z, initial.validBlock z → body.AgreesAt exit z := by
    intro z old
    have apart : z ≠ b := by rintro rfl; exact fresh old
    exact (inc.agreesAt_of_ne apart).trans (agrees z (Nat.lt_of_lt_of_le old stored.next))
  have active : Memory.ActiveLocals p rt locals m exit := by
    refine ⟨bodyFrame.allocated.ofAgreesAt size
      (fun addr => before _ (original.allocated.blockValid addr)), ?_⟩
    refine ⟨by rw [size]; exact bodyFrame.preserved.frontierMonotone, ?_⟩
    intro z old
    exact (bodyFrame.preserved.agrees _ old).trans
      (before _ (original.preserved.validBlock old))
  obtain ⟨dest, dst⟩ := entry.localLookup site.dst
  obtain ⟨assigned, put, last⟩ := active.store entry dst (.pointer _ _) (.pointer b .zero)
  have destOld := original.allocated.blockValid dst
  have atBlock := (agrees b valid).trans (Memory.assignLocation_agreesAt_of_ne
    (by rintro rfl; exact fresh destOld) put)
  have unchanged := kept.agrees b valid
  obtain ⟨final, drop, write, same⟩ := restore p d
    ((unchanged.load _ _).symm.trans count)
    ((unchanged.validAccess _ _ _).symm.trans writable) inc atBlock
  have initialBlock : ∀ z, initial.validBlock z → assigned.AgreesAt final z :=
    fun z old => Memory.State.store_agreesAt_of_ne (by rintro rfl; exact fresh old) write
  have frame : Memory.ActiveLocals p rt locals m final :=
    ⟨last.allocated.ofAgreesAt (Memory.State.nextBlock_store write)
      (fun addr => initialBlock _ (original.allocated.blockValid addr)),
      last.preserved.store (fun h => fresh (original.preserved.validBlock h)) write⟩
  have preserve : ∀ {x w}, x ≠ l.second.dst → Reads p rt locals t x w →
      Reads p rt locals assigned x w := by
    rintro x w diff ⟨z, addr, read⟩
    refine ⟨z, addr, Memory.assign_preserves_other_dereference ?_ put ?_⟩
    · exact fun h => diff (Memory.functionEntry_localBlocksInjective p rt entry addr dst h.symm)
    · unfold Memory.dereference
      rw [← (before _ (original.allocated.blockValid addr)).dereferenceLocation,
        ← kept.dereferenceLocation (stored.frame.allocated.blockValid addr)]
      exact read
  have move : ∀ {x w}, Reads p rt locals assigned x w → Reads p rt locals final x w := by
    rintro x w ⟨_, addr, read⟩
    refine ⟨_, addr, ?_⟩
    unfold Memory.dereference
    rw [← (initialBlock _ (original.allocated.blockValid addr)).dereferenceLocation]
    exact read
  have next : t.nextBlock.toNat ≤ final.nextBlock.toNat := by
    rw [Memory.State.nextBlock_store write, Memory.nextBlock_assignLocation put, size]
    exact kept.frontierMonotone
  have stable : ∀ z, ¬ initial.validBlock z → t.validBlock z → t.AgreesAt final z := by
    intro z new live
    by_cases eq : z = b
    · subst z
      exact unchanged.trans same
    have localStore : exit.AgreesAt assigned z :=
      Memory.assignLocation_agreesAt_of_ne (by rintro rfl; exact new destOld) put
    have release := localStore.trans (Memory.State.store_agreesAt_of_ne eq write)
    exact (kept.agrees z live).trans
      ((inc.agreesAt_of_ne eq).trans ((agrees z live).trans release))
  have cast : CastedValue (clightModel p rt) object (.pointer b .zero) := fun _ => rfl
  have read := (Laws.byValueAssignment p rt).byValueReadback
    (type := object) (.pointer _ _) cast put
  refine ⟨final, ⟨frame, Nat.le_trans stored.next next, move ⟨_, dst, read⟩,
    stored.fresh.after next stable, stored.fresh.read stored.value stable⟩,
    fun diff h => move (preserve diff h), ?_⟩
  let k : Continuation (clightModel p rt) :=
    .sequence (.assign (.variable l.second.dst object) (.tempVariable l.second.tmp object))
      (.sequence (releaseThen l.dec l.first.dst tail) .stop)
  obtain ⟨_, steps⟩ := run fn l.second.tmp locals latest k
  let target := (Laws.globalEnvironment p rt t).resolveFunctionMember release.namesNodup site.member
    locals (entry.localAbsent site.absent)
  obtain ⟨_, src, loaded⟩ := preserve ne stored.read
  have eval : EvalExprList (clightModel p rt) locals
      (latest.set l.second.tmp (.pointer b .zero)) assigned
      [.variable l.first.dst object] [object] [.pointer b .zero] :=
    .cons (.lvalue (.local src) loaded) (cast _) .nil
  exact ⟨_, .cons .sequence <| .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
    .cons (.call (argumentTypes := [object, object]) (resultType := object)
      (convention := Clight.defaultCallingConvention) rfl (abi ▸ target.evaluation latest)
      passed target.findFunction abi) <| steps.trans <| .cons .skipSequence <|
    .cons (.assign (.local dst) Tactic.ClightSteps.EvalExpr.temp_set_self (cast _) put) <|
    .cons .skipSequence <| .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
    (release.callSteps (entry.localAbsent release.absent) eval drop).trans <|
    .cons .skipSequence (.refl _)⟩

end CertiLean.EmitC.ArithmeticChain

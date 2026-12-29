/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ArithmeticSuffix

/-!
# Comparing and then releasing an arithmetic result

The comparison header keeps its inputs. After the byte assignment,
the caller still owns the intermediate and can release it. The return
reads the byte from the final memory, including when the decrement
freed a large number.
-/

@[expose] public section

namespace CertiLean.EmitC.ArithmeticChain

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open Contract (NatComparison)
open OwnedNumber (Stored decrement)

local notation "byte" => ScalarClight.uint8Type

/-- The byte return uses the result local, after the decrement has
finished and the caller has resumed. -/
def byteReturn (dec middle dst : Clight.Ident) : Clight.Statement :=
  let callee := Clight.Expr.variable dec
    (.function [object] .void Clight.defaultCallingConvention)
  .sequence (.sequence .skip (.call none callee [.variable middle object]))
    (.sequence .skip (.return (some (.variable dst byte))))

/-- The comparison precedes the decrement of the arithmetic result. -/
def Layout.test (l : Layout) : Clight.Statement :=
  let x := l.pick l.first.dst l.other
  let y := l.pick l.other l.first.dst
  let call := l.second.call.call byte [object, object] [.variable x object, .variable y object]
  .sequence (.sequence (.sequence .skip call)
    (.assign (.variable l.second.dst byte) (.tempVariable l.second.tmp byte)))
    (byteReturn l.dec l.first.dst l.second.dst)

/-- A comparison helper and the external checked release at their
actual names and types in this program. -/
structure CheckTest (p : CheckedProgram) (fn : Clight.Function) (l : Layout)
    (c : NatComparison) (ids : NatCompareClight.Identifiers) : Prop where
  domain : c.domain = .nat
  valid : Valid p fn l.second c ids
  release : ExternalTarget p fn l.dec decrement [object] .void Clight.defaultCallingConvention
  returns : fn.returnType = byte

variable {p : CheckedProgram} {d : DigitTable}
  {locals : LocalEnvironment (clightModel p (chosenBase p d.ghost))}
  {temps : TempEnvironment (clightModel p (chosenBase p d.ghost))}
  {fn : Clight.Function} {l : Layout} {m initial start t : Memory.State}
  {xs : List Value} {v w : Value} {a b : Nat}
  {c : NatComparison} {ids : NatCompareClight.Identifiers}

/-- A natural reading remains valid in the comparison header's own frame. -/
private theorem stable (domain : c.domain = .nat)
    (h : Numbers.Reads Numbers.nat d.ghost t v a) :
    ∀ u, t.PreservesExistingBlocks u → c.domain.read d.ghost u v = some a := by
  intro u kept
  rw [domain]
  change (d.ghost.natOf u v).map Int.ofNat = some _
  rw [show d.ghost.natOf u v = some a from (h.preserved d.ghost_framed kept).value]
  rfl

/-- The comparison updates a byte local. Hence the word to release and
the heap block it might designate remain available. -/
theorem CheckTest.runSaved (test : CheckTest p fn l c ids)
    (entry : Laws.Clight1FunctionEntry p (chosenBase p d.ghost) fn xs m locals temps initial)
    (stored : Saved p d locals m start t l.first.dst v Numbers.nat a)
    (earlier : initial.nextBlock.toNat ≤ start.nextBlock.toNat)
    (keep : Reads p (chosenBase p d.ghost) locals t l.other w)
    (number : Numbers.Reads Numbers.nat d.ghost t w b)
    (latest : TempEnvironment (clightModel p (chosenBase p d.ghost))) :
    Returns p (chosenBase p d.ghost) fn locals m l.test latest t
      (NatCompare.natTest c (l.pick a b) (l.pick b a)).toUInt8 := by
  let rt := chosenBase p d.ghost
  have made : Numbers.Reads Numbers.nat d.ghost t v a := ⟨stored.value, stored.fresh.live⟩
  have ready : ∃ u w, Reads p rt locals t (l.pick l.first.dst l.other) u ∧
      Reads p rt locals t (l.pick l.other l.first.dst) w ∧
      Numbers.Reads Numbers.nat d.ghost t u (l.pick a b) ∧
      Numbers.Reads Numbers.nat d.ghost t w (l.pick b a) := by
    unfold Layout.pick
    split
    · exact ⟨_, _, keep, stored.read, number, made⟩
    · exact ⟨_, _, stored.read, keep, made, number⟩
  obtain ⟨x, y, ⟨_, lx, rx⟩, ⟨_, ly, ry⟩, left, right⟩ := ready
  have scalar : IsScalarRuntimeLayer.Includes rt :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  obtain ⟨exit, ext, resume⟩ := NatComparison.dec_callReturn test.valid.slice scalar
    (Code.registry p d.ghost) (x := x) (y := y) t
    (stable test.domain left) (stable test.domain right)
  rw [NatCompare.natTest_eq_test]
  let result := c.test (Int.ofNat (l.pick a b)) (Int.ofNat (l.pick b a))
  let value := Value.int result.toUInt8.toUInt32
  have eq : Value.int (if result then 1 else 0) = value := by
    unfold value
    cases result <;> rfl
  erw [eq] at resume
  have cast : CastedValue (clightModel p rt) byte value := (UIntWidth.uint8.canonical _).cast_eq
  obtain ⟨dest, dst⟩ := entry.localLookup test.valid.localVar
  obtain ⟨last, put, frame⟩ :=
    (stored.frame.afterCall ext).store entry dst (.int _ _ _) value
  have read := (Laws.byValueAssignment p rt).byValueReadback
    (type := byte) (.int _ _ _) cast put
  obtain ⟨_, src, get⟩ := stored.read.after entry stored.frame ext dst put
  have original := (Memory.ActiveLocals.ofEntry entry).allocated
  have fresh := freshFrom stored.fresh earlier
  have live : OwnedNumber.Fresh initial last v := by
    refine fresh.after ?_ ?_
    · rw [Memory.nextBlock_assignLocation put]
      exact ext.frontierMonotone
    · intro b new valid
      exact (ext.agrees _ valid).trans (Memory.assignLocation_agreesAt_of_ne
        (by rintro rfl; exact new (original.blockValid dst)) put)
  obtain ⟨freed, call, frontier, agrees⟩ := live.release p d
  have saved : ∀ b, initial.validBlock b → last.AgreesAt freed b :=
    fun _ valid => agrees _ (live.different valid)
  have lastFrame : Memory.ActiveLocals p rt locals m freed := by
    refine ⟨frame.allocated.ofAgreesAt frontier (fun found =>
      saved _ (original.blockValid found)), ⟨?_, ?_⟩⟩
    · rw [frontier]
      exact frame.preserved.frontierMonotone
    · intro b valid
      exact (frame.preserved.agrees _ valid).trans
        (saved _ ((Memory.ActiveLocals.ofEntry entry).preserved.validBlock valid))
  obtain ⟨final, free, kept⟩ := lastFrame.free entry
  have loaded : Memory.dereference byte freed dest .zero .full value := by
    unfold Memory.dereference
    rw [← (saved _ (original.blockValid dst)).dereferenceLocation]
    exact read
  let ts := latest.set l.second.tmp value
  have eval : EvalExprList (clightModel p rt) locals ts last
      [.variable l.first.dst object] [object] [v] :=
    .cons (.lvalue (.local src) get) (live.canonical.cast_eq _) .nil
  let k : Continuation (clightModel p rt) :=
    .sequence (.assign (.variable l.second.dst byte) (.tempVariable l.second.tmp byte))
      (.sequence (byteReturn l.dec l.first.dst l.second.dst) .stop)
  obtain ⟨_, run⟩ := resume fn l.second.tmp locals latest k
  have target := (Laws.globalEnvironment p rt t).resolveFunctionMember test.valid.slice.namesNodup
    test.valid.member locals (entry.localAbsent test.valid.absent)
  have lcast := NatComparison.cast_of_read (program := p) (runtime := rt) (c := c)
    (stable test.domain left t (.refl _)) t
  have rcast := NatComparison.cast_of_read (program := p) (runtime := rt) (c := c)
    (stable test.domain right t (.refl _)) t
  refine ⟨final, kept, _, .cons .sequence <| .cons .sequence <| .cons .sequence <|
    .cons .skipSequence <|
    .cons (.call (argumentTypes := [object, object]) (resultType := byte)
      (convention := Clight.defaultCallingConvention) rfl (target.evaluation latest)
      (.cons (.lvalue (.local lx) rx) lcast (.cons (.lvalue (.local ly) ry) rcast .nil))
      target.findFunction rfl) <| run.trans <| .cons .skipSequence <|
    .cons (.assign (.local dst) Tactic.ClightSteps.EvalExpr.temp_set_self (cast _) put) <|
    .cons .skipSequence <| .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
    (test.release.callSteps (entry.localAbsent test.release.absent) eval call).trans <|
    .cons .skipSequence <| .cons .sequence <| .cons .skipSequence <|
    .single (.returnSome (.lvalue (.local dst) loaded) ?_ free)⟩
  rw [test.returns]
  exact cast _

/-- Immediate use of the result, with no intervening instructions. -/
theorem CheckTest.run (test : CheckTest p fn l c ids)
    (entry : Laws.Clight1FunctionEntry p (chosenBase p d.ghost) fn xs m locals temps initial)
    (stored : Stored p d locals m initial start t l.first.dst v Numbers.nat a)
    (earlier : initial.nextBlock.toNat ≤ start.nextBlock.toNat)
    (keep : Reads p (chosenBase p d.ghost) locals t l.other w)
    (number : Numbers.Reads Numbers.nat d.ghost t w b)
    (latest : TempEnvironment (clightModel p (chosenBase p d.ghost))) :
    Returns p (chosenBase p d.ghost) fn locals m l.test latest t
      (NatCompare.natTest c (l.pick a b) (l.pick b a)).toUInt8 :=
  test.runSaved entry (Saved.ofStored stored) earlier keep number latest

end CertiLean.EmitC.ArithmeticChain

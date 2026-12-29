/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ArithmeticTransfer

/-!
# Executing three arithmetic operations

The two decrements use the same external target and the same digit
table as the initial calls. The first parameter survives both calls
and the first decrement, so it may be used in the last operation.
-/

@[expose] public section

namespace CertiLean.EmitC.ArithmeticChain.Triple

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open DirectCall (Slots)
open OwnedNumber
open Pair (Begins)

variable {A B : Type} {e : Numbers.Codec A} {p : CheckedProgram} {d : DigitTable}
  {single : Bool} {q : Caller} {i : Closing.Input}
  {a b c mid next : A} {fn f g h : Clight.Function} {fs : List Clight.Ident}

/-- Read the selected parameter words. In the unary case the repeated
local is used only in constructing the common execution rule. -/
private theorem initialWords {xs vs : List Value} {m initial : Memory.State}
    {locals : LocalEnvironment (clightModel p (chosenBase p d.ghost))}
    {ts : TempEnvironment (clightModel p (chosenBase p d.ghost))}
    {x y z : Clight.Ident}
    (entry : Laws.Clight1FunctionEntry p (chosenBase p d.ghost) fn xs m locals ts initial)
    (passed : DirectCall.Passes p (chosenBase p d.ghost) fn.parameters xs
      (arguments single x y z) vs)
    (data : Numbers.Args e d.ghost m vs (arguments single a b c))
    (cast : ∀ {v n}, Numbers.Reads e d.ghost m v n → Scalar.CanonicalFor object v) :
    let rt := chosenBase p d.ghost
    ∃ u v w, Reads p rt locals initial x u ∧ Reads p rt locals initial (right single x y) v ∧
      Reads p rt locals initial z w ∧ Numbers.Reads e d.ghost m u a ∧
      Numbers.Reads e d.ghost m v (right single a b) ∧ Numbers.Reads e d.ghost m w c := by
  cases single
  · cases data with | cons first rest =>
    obtain ⟨_, _, rfl, second, third⟩ := Numbers.Args.pair rest
    cases passed with | cons left rest =>
    cases rest with | cons rhs rest =>
    cases rest with | cons other _ =>
    exact ⟨_, _, _, initialRead entry left (cast first).cast_eq,
      initialRead entry rhs (cast second).cast_eq, initialRead entry other (cast third).cast_eq,
      first, second, third⟩
  · obtain ⟨_, _, rfl, first, third⟩ := Numbers.Args.pair data
    cases passed with | cons left rest =>
    cases rest with | cons other _ =>
    have initial := initialRead entry left (cast first).cast_eq
    exact ⟨_, _, _, initial, initial, initialRead entry other (cast third).cast_eq,
      first, first, third⟩

/-- The source result is returned in all memories representing the selected
parameters. Each invocation uses a single digit table throughout. -/
def Computes (i : Closing.Input) (s : Slots (count single)) (e : Numbers.Codec A) (a b c : A)
    (view : B → A) (inj : Function.Injective view) (result : B) : Prop :=
  ∀ d : DigitTable,
    let rt := chosenBase i.program d.ghost
    TotalCorrect (clightMemorySystem i.program rt i.function)
      ((inputs i.program d s e a b c).atCalls (fun _ _ h => h))
      ((DirectCall.projected (Numbers.output e d.ghost) view inj).outputs i.program rt)
      (fun _ => result)

variable {s : Slots (count single)}

/-- The middle operation may retain the intermediate. Both paths leave
a single owned result, ready to pass to the last operation. -/
theorem totalWith (ok : Checked i q single s f g h fs)
    (view : B → A) (inj : Function.Injective view) (result : B)
    (one : Begins i.program single e f a (right single a b) mid)
    (two : Transfer i.program e g q.layout mid c next)
    (three : Begins i.program single e h next a (view result)) :
    Computes i s e a b c view inj result := by
  intro d
  let p := i.program
  let rt := chosenBase p d.ghost
  let l := q.layout
  refine DirectCall.totalWith ok.member ok.closed
    ((oneResult_chosenBase p d.ghost).externalsFunctional _ _) (inputs p d s e a b c)
    (fun _ _ h => h) (DirectCall.projected (Numbers.output e d.ghost) view inj) result ?_
  rintro ⟨xs, m, _⟩ ⟨vs, selected, data⟩
  obtain ⟨locals, ts, initial, entry⟩ := Laws.functionEntry_nonempty p rt i.function xs m
    ok.distinct (fun param member => byValueType_of_byValue
      (List.all_eq_true.mp ok.byval param.2 (List.mem_map_of_mem member))) (by
      rw [ok.shape]
      exact ok.slots.1.trans selected.1)
  have params : i.function.parameters = (q.selection single).parameters := by rw [ok.shape]; rfl
  have passed := DirectCall.Slots.passes ok.slots selected p rt
  rw [← params] at passed
  obtain ⟨x, y, z, left, rhs, other, ra, rb, rc⟩ := initialWords
    (x := l.left) (y := l.right) (z := l.other) entry passed data (fun h => two.cast h)
  have names := i.programCertificate.definitionNamesNodup
  have frame := Memory.ActiveLocals.ofEntry entry
  obtain ⟨t, u, first, call₁⟩ := operationStep one (fun h => two.cast h) names ok.first
    entry frame left rhs (ra.preserved d.ghost_framed frame.preserved)
    (rb.preserved d.ghost_framed frame.preserved) ts
  let ts₁ := ts.set l.first.tmp u
  obtain ⟨freed, w, retained, move, tr₂, step₂⟩ := two.step (tail := q.tail single)
    ok.second ok.release ok.saved₁ entry first (first.keep ok.keep other)
    (rc.preserved d.ghost_framed first.frame.preserved) ts₁
  let ts₂ := ts₁.set l.second.tmp w
  have kept := move ok.left₂ (first.keep ok.left₁ left)
  obtain ⟨_, result, third, call₃⟩ := operationStep three (fun h => two.cast h) names ok.third
    entry retained.frame retained.read kept ⟨retained.value, retained.fresh.live⟩
    (ra.preserved d.ghost_framed retained.frame.preserved) ts₂
  obtain ⟨final, tr₅, value, returned⟩ := third.finish ok.release (by rw [ok.shape]; rfl) entry
    (third.keep ok.saved₂ retained.read) retained.fresh retained.next (ts₂.set q.last.tmp result)
  obtain ⟨tr₁, step₁⟩ := call₁ (q.middle single)
  obtain ⟨tr₄, step₃⟩ := call₃ (finish l.dec l.second.dst q.last.dst)
  have body : i.function.body = .label l.start (.sequence
      (operation l.first single l.left (right single l.left l.right)) (q.middle single)) := by
    rw [ok.shape]
    rfl
  refine ⟨result, final, (clightModel p rt).emptyTrace :: (clightModel p rt).emptyTrace ::
    (tr₁ ++ (tr₂ ++ (tr₄ ++ tr₅))), value, .cons (.internalFunction entry) ?_⟩
  rw [body]
  exact .cons .label (step₁.trans (step₂.trans (step₃.trans returned)))

/-- Every call builds a fresh result. The next operation can read the
current result and the indicated original argument, even if all original
parameter words coincide. -/
theorem total (ok : Checked i q single s f g h fs)
    (view : B → A) (inj : Function.Injective view) (result : B)
    (one : Begins i.program single e f a (right single a b) mid)
    (two : Binary i.program e g (q.layout.pick mid c) (q.layout.pick c mid) next)
    (three : Begins i.program single e h next a (view result)) :
    Computes i s e a b c view inj result := by
  exact totalWith ok view inj result one (Transfer.ofBinary two) three

end CertiLean.EmitC.ArithmeticChain.Triple

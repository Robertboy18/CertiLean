/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.OwnedRelease

/-!
# Reusing the last arithmetic call and release

The temporary supplied to the second call can come from a unary or a
binary header, possibly after a literal or some field reads. The proof
records the frame after these preparations and works in either operand order.
-/

@[expose] public section

namespace CertiLean.EmitC.ArithmeticChain

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open OwnedNumber

/-- Arguments in operand order, including the position of the
intermediate in the second call. -/
structure Layout where
  parameters : List (Clight.Ident × Clight.CType)
  start : Clight.Ident
  left : Clight.Ident
  right : Clight.Ident
  other : Clight.Ident
  first : Test
  second : Test
  reverse : Bool
  dec : Clight.Ident

/-- The parameter selection when the first two operands and the
remaining argument are considered together. -/
def Layout.selection (l : Layout) : DirectCall.Layout :=
  ⟨l.parameters, [l.left, l.right, l.other], l.first.dec, l.start, l.first.dst, l.first.tmp⟩

/-- The same permutation selects the identifiers and their values. -/
def Layout.pick {α : Type} (l : Layout) (x y : α) := if l.reverse then y else x

/-- The remaining binary call, release and return. -/
def Layout.tail (l : Layout) : Clight.Statement :=
  .sequence
    (instruction l.second (l.pick l.first.dst l.other) (l.pick l.other l.first.dst))
    (finish l.dec l.first.dst l.second.dst)

/-- The function includes the complete label, statements and all slots. -/
def Layout.function (l : Layout) : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := l.parameters
  variables := [(l.first.dst, object), (l.second.dst, object)]
  temporaries := [(l.second.tmp, object), (l.first.tmp, object)]
  body := .label l.start (.sequence (instruction l.first l.left l.right) l.tail)

/-- Only the second numerical helper and the decrement are used in this suffix. -/
structure Suffix (p : CheckedProgram) (fn : Clight.Function)
    (l : Layout) (g : Clight.Function) : Prop where
  second : Site p fn l.second g
  saved : l.first.dst ≠ l.second.dst
  release : ExternalTarget p fn l.dec decrement [object] .void Clight.defaultCallingConvention
  returns : fn.returnType = object

variable {A : Type} {e : Numbers.Codec A} {p : CheckedProgram} {d : DigitTable}
  {locals : LocalEnvironment (clightModel p (chosenBase p d.ghost))}
  {temps : TempEnvironment (clightModel p (chosenBase p d.ghost))}
  {fn g : Clight.Function} {l : Layout} {m initial start t : Memory.State}
  {xs : List Value} {v w : Value} {mid c r : A}

/-- A result kept across unrelated operations. These are precisely
the facts required when this word is used and then decremented. -/
structure Saved (p : CheckedProgram) (d : DigitTable)
    (locals : LocalEnvironment (clightModel p (chosenBase p d.ghost)))
    (m start t : Memory.State) (dst : Clight.Ident) (v : Value)
    (e : Numbers.Codec A) (n : A) : Prop where
  frame : Memory.ActiveLocals p (chosenBase p d.ghost) locals m t
  next : start.nextBlock.toNat ≤ t.nextBlock.toNat
  read : Reads p (chosenBase p d.ghost) locals t dst v
  fresh : OwnedNumber.Fresh start t v
  value : e.read d.ghost t v = some n

/-- Forget the changes made by a completed assignment. -/
theorem Saved.ofStored {dst : Clight.Ident}
    (step : Stored p d locals m initial start t dst v e mid) :
    Saved p d locals m start t dst v e mid :=
  ⟨step.frame, step.next, step.read, step.fresh, step.value⟩

/-- Assigning a new result to another local preserves a pending release,
including any allocated block and its reference count. -/
theorem Saved.after {B : Type} {other : Numbers.Codec B} {result : B}
    {dst to : Clight.Ident} {u : Memory.State}
    (saved : Saved p d locals m start t dst v e mid)
    (step : Stored p d locals m initial t u to w other result)
    (earlier : initial.nextBlock.toNat ≤ start.nextBlock.toNat) (ne : dst ≠ to) :
    Saved p d locals m start u dst v e mid := by
  have same : ∀ b, ¬ start.validBlock b → t.validBlock b → t.AgreesAt u b :=
    fun b fresh => step.stable b (fun old => fresh (Nat.lt_of_lt_of_le old earlier))
  exact ⟨step.frame, Nat.le_trans saved.next step.next, step.keep ne saved.read,
    saved.fresh.after step.next same, saved.fresh.read saved.value same⟩

/-- An object allocated after an earlier prefix is also fresh for the caller. -/
theorem freshFrom (h : OwnedNumber.Fresh start t v)
    (next : initial.nextBlock.toNat ≤ start.nextBlock.toNat) :
    OwnedNumber.Fresh initial t v := by
  cases h with
  | tagged odd => exact .tagged odd
  | heap new valid header count write =>
    exact .heap (fun old => new (Nat.lt_of_lt_of_le old next)) valid header count write

/-- The second call sees the first result and another live operand, in
the order recorded in the emitted function. -/
theorem Suffix.runSaved (suffix : Suffix p fn l g)
    (two : Binary p e g (l.pick mid c) (l.pick c mid) r)
    (entry : Laws.Clight1FunctionEntry p (chosenBase p d.ghost) fn xs m locals temps initial)
    (stored : Saved p d locals m start t l.first.dst v e mid)
    (earlier : initial.nextBlock.toNat ≤ start.nextBlock.toNat)
    (keep : Reads p (chosenBase p d.ghost) locals t l.other w)
    (number : Numbers.Reads e d.ghost t w c)
    (latest : TempEnvironment (clightModel p (chosenBase p d.ghost))) :
    let rt := chosenBase p d.ghost
    ∃ result final tr, e.read d.ghost final result = some r ∧
      Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.executing fn l.tail .stop locals latest t) tr (.returning result .stop final) := by
  let rt := chosenBase p d.ghost
  have made : Numbers.Reads e d.ghost t v mid := ⟨stored.value, stored.fresh.live⟩
  have ready : ∃ u w, Reads p rt locals t (l.pick l.first.dst l.other) u ∧
      Reads p rt locals t (l.pick l.other l.first.dst) w ∧
      Numbers.Reads e d.ghost t u (l.pick mid c) ∧ Numbers.Reads e d.ghost t w (l.pick c mid) := by
    unfold Layout.pick
    split
    · exact ⟨_, _, keep, stored.read, number, made⟩
    · exact ⟨_, _, stored.read, keep, made, number⟩
  obtain ⟨_, _, lhs, rhs, ha, hb⟩ := ready
  obtain ⟨_, result, last, next⟩ := two.step suffix.release.namesNodup suffix.second entry
    stored.frame lhs rhs ha hb latest
  obtain ⟨final, _, value, returned⟩ := last.finish suffix.release suffix.returns entry
    (last.keep suffix.saved stored.read) (freshFrom stored.fresh earlier)
    (Nat.le_trans earlier stored.next) (latest.set l.second.tmp result)
  obtain ⟨_, body⟩ := next (finish l.dec l.first.dst l.second.dst)
  exact ⟨result, final, _, value, body.trans returned⟩

/-- Immediate use of the result, with no intervening instructions. -/
theorem Suffix.run (suffix : Suffix p fn l g)
    (two : Binary p e g (l.pick mid c) (l.pick c mid) r)
    (entry : Laws.Clight1FunctionEntry p (chosenBase p d.ghost) fn xs m locals temps initial)
    (stored : Stored p d locals m initial start t l.first.dst v e mid)
    (earlier : initial.nextBlock.toNat ≤ start.nextBlock.toNat)
    (keep : Reads p (chosenBase p d.ghost) locals t l.other w)
    (number : Numbers.Reads e d.ghost t w c)
    (latest : TempEnvironment (clightModel p (chosenBase p d.ghost))) :
    let rt := chosenBase p d.ghost
    ∃ result final tr, e.read d.ghost final result = some r ∧
      Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.executing fn l.tail .stop locals latest t) tr (.returning result .stop final) :=
  suffix.runSaved two entry (Saved.ofStored stored) earlier keep number latest

end CertiLean.EmitC.ArithmeticChain

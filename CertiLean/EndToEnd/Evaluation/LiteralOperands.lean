/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ArithmeticLiteral

/-!
# A literal, two calls and a checked release

Supply one or two parameter words and a literal to two consecutive
operations. The second operation can reuse the literal or take another
parameter. The proof checks both operand permutations independently.
-/

@[expose] public section

namespace CertiLean.EmitC.ArithmeticChain.LiteralOperands

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open DirectCall (Slots)
open OwnedNumber (Stored Binary)

/-- Two independent permutations and the actual unsigned literal. -/
structure Caller where
  layout : Layout
  lit : Literal
  reverse : Bool

/-- Put the literal on the left or right of the first call. -/
def Caller.pick {α : Type} (q : Caller) (a b : α) := if q.reverse then b else a

/-- Use one source parameter if the second call reuses the literal. -/
abbrev count (single : Bool) : Nat := if single then 1 else 2

/-- The selected names must agree with the indicated positions. -/
def Caller.selection (q : Caller) (single : Bool) : DirectCall.Layout :=
  { q.layout.selection with
    operands := Pair.operands single q.layout.left q.layout.other }

/-- The argument supplied alongside the intermediate to the second call. -/
def Caller.other (q : Caller) (single : Bool) (b : Nat) : Nat :=
  if single then q.lit.value.toNat else b

/-- First arithmetic call on the parameter and the literal. -/
def Caller.operation (q : Caller) : Clight.Statement :=
  OwnedNumber.instruction q.layout.first (q.pick q.layout.left q.lit.dst)
    (q.pick q.lit.dst q.layout.left)

/-- Build every declaration and statement of the wrapper. -/
def Caller.function (q : Caller) (ty : Clight.CType) (rest : Clight.Statement) :
    Clight.Function where
  returnType := ty
  callingConvention := Clight.defaultCallingConvention
  parameters := q.layout.parameters
  variables := [(q.lit.dst, object), (q.layout.first.dst, object), (q.layout.second.dst, ty)]
  temporaries := [(q.layout.second.tmp, ty), (q.layout.first.tmp, object), (q.lit.tmp, object)]
  body := .label q.layout.start (q.lit.setup (.sequence q.operation rest))

/-- Recover a proposed layout from the generated body. The subsequent
equality check includes the literal, the operands and the decrement. -/
def inspect (fn : Clight.Function) (first second : Bool) : Option Caller := do
  let .label start (.sequence prepare (.sequence fst (.sequence snd (.sequence release _)))) :=
    fn.body | none
  let .sequence (.sequence _ (.call _ _ [.constInt n _])) _ := prepare | none
  let .sequence (.sequence _ (.call _ (.variable c _) [.variable x _, .variable y _])) _ := fst
    | none
  let .sequence (.sequence _ (.call _ (.variable k _) [.variable u _, .variable v _])) _ := snd
    | none
  let .sequence _ (.call _ (.variable dec _) _) := release | none
  let [(lit, _), (a, _), (b, _)] := fn.variables | none
  let [(s, _), (t, _), (w, _)] := fn.temporaries | none
  return ⟨⟨fn.parameters, start, if first then y else x, lit, if second then u else v,
    ⟨c, t, a⟩, ⟨k, s, b⟩, second, dec⟩, ⟨w, lit, n⟩, first⟩

/-- The literal must have its own local. If it is reused, the later
call must use that same local. -/
structure Checked (i : Closing.Input) (q : Caller) (single : Bool) (s : Slots (count single))
    (ty : Clight.CType) (tail : Clight.Statement) (k : NatArithClight.Kind)
    (fs : List Clight.Ident) : Prop where
  shape : i.function = q.function ty tail
  distinct : ((i.function.parameters ++ i.function.variables).map Prod.fst).Nodup
  byval : (i.function.parameters.map Prod.snd).all byValue = true
  slots : s.Matches (q.selection single)
  literal : LiteralSite i.function q.lit
  parameter : q.layout.left ≠ q.lit.dst
  reused : if single then q.layout.other = q.lit.dst else q.layout.other ≠ q.lit.dst
  saved : q.layout.other ≠ q.layout.first.dst
  first : OwnedNumber.Site i.program i.function q.layout.first (NatArithRun.lp64Function k)
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: fs) = true

variable {i : Closing.Input} {q : Caller} {single : Bool}
  {ty : Clight.CType} {tail : Clight.Statement} {k : NatArithClight.Kind}
  {fs : List Clight.Ident} {a b mid : Nat} {d : DigitTable}

/-- Every selected collection of natural values fits a joint heap.
The single-parameter case selects just that word. -/
noncomputable def inputs (p : CheckedProgram) (d : DigitTable) (s : Slots (count single))
    (a b : Nat) : Inputs Unit (ClightCall p (chosenBase p d.ghost)) :=
  s.inputs p _ (fun m vs => Numbers.Args Numbers.nat d.ghost m vs (Pair.operands single a b)) (by
    obtain ⟨m, vs, _, rep⟩ :=
      Numbers.covers Numbers.nat (OwnedNumber.reader d) (Pair.operands single a b) Memory.empty
    refine ⟨m, vs, ?_, rep⟩
    rw [rep.length_eq]
    cases single <;> rfl)

variable {s : Slots (count single)}

/-- Execution through the first arithmetic assignment. The last call
is supplied with a fresh word and a separate local. -/
def Prepared (i : Closing.Input) (q : Caller) (d : DigitTable) (tail : Clight.Statement)
    (xs : List Value) (m : Memory.State) (mid other : Nat) : Prop :=
  let p := i.program
  let rt := chosenBase p d.ghost
  ∃ locals ts initial start t v w latest,
    Laws.Clight1FunctionEntry p rt i.function xs m locals ts initial ∧
    Stored p d locals m initial start t q.layout.first.dst v Numbers.nat mid ∧
    initial.nextBlock.toNat ≤ start.nextBlock.toNat ∧ Reads p rt locals t q.layout.other w ∧
    Numbers.Reads Numbers.nat d.ghost t w other ∧
    ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
      (.calling (.internal i.function) xs .stop m) tr
      (.executing i.function tail .stop locals latest t)

/-- A small reading is immediate and can be used in any heap. -/
theorem small {m : Memory.State} {v : Value} {n : Nat}
    (h : Numbers.Reads Numbers.nat d.ghost m v n) (fits : n < Source.Model.bound)
    (t : Memory.State) : Numbers.Reads Numbers.nat d.ghost t v n := by
  rcases Contract.NatComparison.natOf_shape h.value with ⟨_, rfl, _, _⟩ | ⟨_, rfl⟩
  · exact ⟨h.value, by rintro _ _ ⟨⟩⟩
  · exact absurd (NatArithRun.mpzOf_of_natOf h.value).1 (Nat.not_le_of_lt fits)

/-- The literal has the value read from the Clight call, with no
assumption about the representation of any argument. -/
theorem prepare {xs vs : List Value} {m : Memory.State}
    (ok : Checked i q single s ty tail k fs)
    (op : Binary i.program Numbers.nat (NatArithRun.lp64Function k)
      (q.pick a q.lit.value.toNat) (q.pick q.lit.value.toNat a) mid)
    (selected : s.Selects xs vs)
    (args : Numbers.Args Numbers.nat d.ghost m vs (Pair.operands single a b)) :
    Prepared i q d tail xs m mid (q.other single b) := by
  let p := i.program
  let rt := chosenBase p d.ghost
  let l := q.layout
  obtain ⟨locals, ts, initial, entry⟩ := Laws.functionEntry_nonempty p rt i.function xs m
    ok.distinct (fun param member => byValueType_of_byValue
      (List.all_eq_true.mp ok.byval param.2 (List.mem_map_of_mem member))) (by
      rw [ok.shape]
      exact ok.slots.1.trans selected.1)
  have params : i.function.parameters = (q.selection single).parameters := by rw [ok.shape]; rfl
  have passed : DirectCall.Passes p rt i.function.parameters xs
      (Pair.operands single l.left l.other) vs := by
    rw [params]
    exact DirectCall.Slots.passes ok.slots selected p rt
  have frame := Memory.ActiveLocals.ofEntry entry
  obtain ⟨start, c, lit, prep⟩ := ok.literal.run (i := i) entry frame ts
  have literal : Numbers.Reads Numbers.nat d.ghost start c q.lit.value.toNat :=
    ⟨lit.value, lit.fresh.live⟩
  have words : ∃ x y, Reads p rt locals start l.left x ∧ Reads p rt locals start l.other y ∧
      Numbers.Reads Numbers.nat d.ghost start x a ∧
      Numbers.Reads Numbers.nat d.ghost m y (q.other single b) := by
    have reuse := ok.reused
    have ne : l.left ≠ q.lit.dst := ok.parameter
    clear selected ok params
    cases single
    · obtain ⟨u, v, rfl, first, second⟩ := Numbers.Args.pair args
      cases passed with | cons x rest =>
      cases rest with | cons y _ =>
      exact ⟨u, v, lit.keep ne (initialRead entry x (op.cast first).cast_eq),
        lit.keep reuse (initialRead entry y (op.cast second).cast_eq),
        first.preserved d.ghost_framed lit.frame.preserved,
        second⟩
    · cases args with | cons first rest =>
      cases rest
      cases passed with | cons x _ =>
      have same : l.other = q.lit.dst := reuse
      rw [same]
      refine ⟨_, _, lit.keep ne (initialRead entry x (op.cast first).cast_eq),
        lit.read, first.preserved d.ghost_framed lit.frame.preserved, small literal ?_ m⟩
      have bound := q.lit.value.toNat_lt
      change q.lit.value.toNat < 2 ^ 63
      omega
  obtain ⟨x, y, left, right, first, second⟩ := words
  have pair : ∃ u v, Reads p rt locals start (q.pick l.left q.lit.dst) u ∧
      Reads p rt locals start (q.pick q.lit.dst l.left) v ∧
      Numbers.Reads Numbers.nat d.ghost start u (q.pick a q.lit.value.toNat) ∧
      Numbers.Reads Numbers.nat d.ghost start v (q.pick q.lit.value.toNat a) := by
    unfold Caller.pick
    split
    · exact ⟨_, _, lit.read, left, literal, first⟩
    · exact ⟨_, _, left, lit.read, first, literal⟩
  obtain ⟨_, _, lhs, rhs, ha, hb⟩ := pair
  obtain ⟨t, v, stored, call⟩ := op.step i.programCertificate.definitionNamesNodup ok.first entry
    lit.frame lhs rhs ha hb (ts.set q.lit.tmp c)
  obtain ⟨tr₁, run⟩ := prep (.sequence q.operation tail)
  obtain ⟨tr₂, step⟩ := call tail
  have body : i.function.body = .label l.start (q.lit.setup (.sequence q.operation tail)) := by
    rw [ok.shape]
    rfl
  refine ⟨locals, ts, initial, start, t, v, y,
    (ts.set q.lit.tmp c).set q.layout.first.tmp v, entry, stored, lit.next,
    stored.keep ok.saved right, ?_, (clightModel p rt).emptyTrace ::
    (clightModel p rt).emptyTrace :: (tr₁ ++ tr₂), .cons (.internalFunction entry) ?_⟩
  · exact second.preserved d.ghost_framed stored.frame.preserved
  rw [body]
  exact .cons .label (run.trans step)

end CertiLean.EmitC.ArithmeticChain.LiteralOperands

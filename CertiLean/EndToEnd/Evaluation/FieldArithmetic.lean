/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.FieldPrefix

/-!
# Executing arithmetic on the selected field words

Obtain three readings from the checked assignments. The first operation
produces a fresh natural, even when all three inputs coincide in memory.
Either an arithmetic header or a comparison can consume the result.
-/

@[expose] public section

namespace CertiLean.EmitC.ArithmeticChain.Fields

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open NaturalOperands (Slot)
open DirectCall (Slots)
open OwnedNumber (Stored Binary)

variable {i : Closing.Input} {d : DigitTable} {q : Caller} {v : Values}
  {s : Slots (count q.param)} {ty : Clight.CType} {tail : Clight.Statement}
  {k : NatArithClight.Kind} {fs : List Clight.Ident} {a b c mid : Nat}

/-- Distinctness of the getter indices only depends on the checked layout. -/
theorem assigned (distinct : (q.slots.map Slot.field).Nodup)
    (fields : v.reads.map NumberSlots.Field.slot = q.slots)
    (left : (q.layout.left, a) ∈ q.words v)
    (right : (q.layout.right, b) ∈ q.words v)
    (other : Last (q.words v) q.layout.other c q.later) : Assignment q v a b c := by
  refine ⟨fields, ?_, left, right, other⟩
  rw [← fields, List.map_map] at distinct
  exact distinct

private theorem names (h : Assignment q v a b c) :
    (v.words q.param).map Prod.fst = q.slots.map Slot.dst ++ q.param.toList := by
  rw [← h.fields]
  simp [Values.words, Values.reads, Function.comp_def]

/-- The last operand is either a preserved input or an immediate built
after the first call. Its assignment keeps the first allocation live. -/
theorem lastOperand {m initial start t : Memory.State} {xs : List Value}
    {locals : LocalEnvironment (clightModel i.program (chosenBase i.program d.ghost))}
    {ts : TempEnvironment (clightModel i.program (chosenBase i.program d.ghost))}
    {words : List (Clight.Ident × Nat)} {later : Option Literal} {u : Value}
    {dst other : Clight.Ident}
    (ok : Later i.function later) (last : Last words other c later) (ne : other ≠ dst)
    (entry : Laws.Clight1FunctionEntry i.program (chosenBase i.program d.ghost)
      i.function xs m locals ts initial)
    (stored : Stored i.program d locals m initial start t dst u Numbers.nat mid)
    (earlier : initial.nextBlock.toNat ≤ start.nextBlock.toNat)
    (ready : Available i.program d locals m start words)
    (latest : TempEnvironment (clightModel i.program (chosenBase i.program d.ghost))) :
    let rt := chosenBase i.program d.ghost
    ∃ final w temps, Saved i.program d locals m start final dst u Numbers.nat mid ∧
      Reads i.program rt locals final other w ∧ Numbers.Reads Numbers.nat d.ghost final w c ∧
      ∃ tr, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing i.function (setup later tail) .stop locals latest t) tr
        (.executing i.function tail .stop locals temps final) := by
  cases later with
  | none =>
    obtain ⟨w, read, number⟩ := ready last
    exact ⟨t, w, latest, Saved.ofStored stored, stored.keep ne read,
      number.preserved d.ghost_framed stored.frame.preserved, _, .refl _⟩
  | some lit =>
    obtain ⟨rfl, rfl⟩ := last
    have site : LiteralSite i.function lit := ok
    obtain ⟨final, w, written, run⟩ := site.run (i := i) entry stored.frame latest
    exact ⟨final, w, _, (Saved.ofStored stored).after written earlier ne.symm,
      written.read, ⟨written.value, written.fresh.live⟩, run tail⟩

/-- Execute the complete function entry, all getter calls, the optional
literal assignment and the first arithmetic call. The global and local
frames required by the final decrement are retained. -/
theorem prepare {m : Memory.State} {xs vs : List Value}
    (ok : Checked i q s ty tail k fs) (h : Assignment q v a b c)
    (op : Binary i.program Numbers.nat (NatArithRun.lp64Function k) a b mid)
    (selected : s.Selects xs vs) (data : v.Holds d q.param m vs) :
    let p := i.program
    let rt := chosenBase p d.ghost
    ∃ locals ts initial start t u w latest,
      Laws.Clight1FunctionEntry p rt i.function xs m locals ts initial ∧
      Saved p d locals m start t q.layout.first.dst u Numbers.nat mid ∧
      initial.nextBlock.toNat ≤ start.nextBlock.toNat ∧ Reads p rt locals t q.layout.other w ∧
      Numbers.Reads Numbers.nat d.ghost t w c ∧
      ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.calling (.internal i.function) xs .stop m) tr
        (.executing i.function tail .stop locals latest t) := by
  let p := i.program
  let rt := chosenBase p d.ghost
  let l := q.layout
  let code := Clight.Statement.sequence
    (OwnedNumber.instruction l.first l.left l.right) (setup q.later tail)
  obtain ⟨locals, ts, initial, entry⟩ := Laws.functionEntry_nonempty p rt i.function xs m
    ok.distinct (fun param member => byValueType_of_byValue
      (List.all_eq_true.mp ok.byval param.2 (List.mem_map_of_mem member))) (by
      rw [ok.shape]
      exact ok.slots.1.trans selected.1)
  have params : i.function.parameters = q.selection.parameters := by rw [ok.shape]; rfl
  have passed := DirectCall.Slots.passes ok.slots selected p rt
  rw [← params] at passed
  obtain ⟨t, latest, before, frame, avail, tr₁, getters⟩ :=
    project (arg := q.arg) (rest := setup q.lit code) ok.inline ok.absent
      (by rw [h.fields]; exact ok.getters) (by rw [h.fields]; exact ok.outside)
      entry passed data
  obtain ⟨start, last, after, active, ready, tr₂, write⟩ :=
    literal (lit := q.lit) (tail := code) (by rw [names h]; exact ok.literal)
      entry frame avail latest
  obtain ⟨x, left, first⟩ := ready h.left
  obtain ⟨y, right, second⟩ := ready h.right
  obtain ⟨u, w, stored, call⟩ := op.step i.programCertificate.definitionNamesNodup ok.first entry
    active left right (first.preserved d.ghost_framed active.preserved)
    (second.preserved d.ghost_framed active.preserved) last
  obtain ⟨tr₃, run⟩ := call (setup q.later tail)
  obtain ⟨final, z, temps, saved, read, number, tr₄, extra⟩ :=
    lastOperand (tail := tail) ok.later h.other ok.saved entry stored
      (Nat.le_trans before after) ready (last.set l.first.tmp w)
  have body : i.function.body = .label l.start
      (NumberSlots.setup q.arg (setup q.lit code) (v.reads.map NumberSlots.Field.slot)) := by
    rw [h.fields, ok.shape]
    rfl
  refine ⟨locals, ts, initial, start, final, w, z, temps, entry, saved,
    Nat.le_trans before after, read, number, (clightModel p rt).emptyTrace ::
    (clightModel p rt).emptyTrace :: (tr₁ ++ (tr₂ ++ (tr₃ ++ tr₄))),
    .cons (.internalFunction entry) ?_⟩
  rw [body]
  exact .cons .label (getters.trans (write.trans (run.trans extra)))

end CertiLean.EmitC.ArithmeticChain.Fields

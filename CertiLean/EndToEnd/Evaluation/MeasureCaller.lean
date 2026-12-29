/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.MeasurePrefix
public import CertiLean.EndToEnd.Evaluation.NaturalOperation

/-!
# A numeric operation on a measured length

Run the projected or direct measure, construct the tagged literal, and
pass both to the checked comparison or arithmetic header in the order
selected by the generated statements.
-/

@[expose] public section

namespace CertiLean.EmitC.ObjectMeasure

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open Contract (NatComparison)

local notation "byte" => ScalarClight.uint8Type
local notation "fromUInt" => LP64ClightContext.sourceIdentifier "lean_unsigned_to_nat"

/-- A measurement and a final call consuming the count and a literal. -/
structure Layout where
  reader : Reader
  lit : Literal
  reverse : Bool
  callee : Clight.Ident
  tmp : Clight.Ident
  dst : Clight.Ident

/-- The first operand of this suffix is the local holding the count. -/
def Layout.suffix (l : Layout) : NaturalOperands.Layout :=
  ⟨{ l.reader.arg with argument := l.reader.dst }, .direct l.lit, l.reverse,
    l.callee, l.tmp, l.dst⟩

/-- Three assignments and the optional projection in the emitted order. -/
def Layout.function (l : Layout) (ty : Clight.CType) : Clight.Function where
  returnType := ty
  callingConvention := Clight.defaultCallingConvention
  parameters := l.reader.arg.function.parameters
  variables := (l.reader.field.toList.map fun f => (f.dst, object)) ++
    [(l.reader.dst, object), (l.lit.dst, object), (l.dst, ty)]
  temporaries := [(l.tmp, ty), (l.lit.tmp, object), (l.reader.tmp, object)] ++
    (l.reader.field.toList.map fun f => (f.tmp, object))
  body := .label l.reader.arg.start <| l.reader.get <| l.reader.measure <|
    l.lit.setup (l.suffix.tail ty)

/-- Recover names and literals from the function. Parameters, types,
statements and all targets are checked by the caller proof. -/
def inspect (fn : Clight.Function) (arg : Nat) (index : Option Nat) (reverse : Bool) :
    Option Layout := do
  let base ← Keep.inspect fn arg true
  let .label _ body := fn.body | none
  let (field, vars, first) ← match index, fn.variables, fn.temporaries, body with
    | none, vars, [_, _, _], _ => pure (none, vars, body)
    | some i, (x, _) :: vars, [_, _, _, (v, _)], .sequence _ next =>
      if h : i < 256 then pure (some (NaturalOperands.Slot.mk v x ⟨i, h⟩), vars, next) else none
    | _, _, _, _ => none
  let [(n, _), (lit, _), (dst, _)] := vars | none
  let (tmp, _) :: (u, _) :: (v, _) :: _ := fn.temporaries | none
  let .sequence (.sequence (.sequence _ (.call _ (.variable measure _) _)) _)
    (.sequence (.sequence (.sequence _ (.call _ _ [.constInt value _])) _)
      (.sequence (.sequence (.sequence _ (.call _ (.variable target _) _)) _) _)) := first | none
  return ⟨⟨base, field, measure, v, n⟩, ⟨u, lit, value⟩, reverse, target, tmp, dst⟩

/-- The complete caller, size contract, literal helpers, optional getter
and final call belong to this checked translation unit. -/
structure Checked (i : Closing.Input) (l : Layout) (k : Kind) (ty : Clight.CType)
    (fs : List Clight.Ident) : Prop where
  shape : i.function = l.function ty
  distinct : ((i.function.parameters ++ i.function.variables).map Prod.fst).Nodup
  byval : (i.function.parameters.map Prod.snd).all byValue = true
  ready : Ready i l.reader k
  fresh : l.reader.dst ≠ l.lit.dst
  dst : (l.lit.dst, object) ∈ i.function.parameters ++ i.function.variables
  literal : fromUInt ∉ (i.function.parameters ++ i.function.variables).map Prod.fst
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: fs ++ Literal.helpers ++
    (if l.reader.field.isSome then NumericField.helpers else [])) = true

/-- The LP64 size bound and object relation match the exact measure entry. -/
def Computes {B : Type} (i : Closing.Input) (l : Layout) (k : Kind) (a : k.Source)
    (out : MemRep B) (result : B) : Prop :=
  let rt := chosenBase i.program MpzGhost.ofExtent
  ∀ fits, TotalCorrect (clightMemorySystem i.program rt i.function)
    ((inputs i.program rt l.reader k a fits).atCalls fun _ _ h => h)
    (out.outputs i.program rt) (fun _ => result)

variable {i : Closing.Input} {l : Layout} {ty : Clight.CType} {fs : List Clight.Ident}
  {B : Type} {k : Kind}

/-- The boxed size and the literal both satisfy the same numerical
representation, with no heap allocation required for either operand. -/
private theorem immediate (m : Memory.State) {n : Nat} (bound : n < Source.Model.bound) :
    Numbers.Reads Numbers.nat MpzGhost.ofExtent m (.long (taggedWord n)) n :=
  ⟨MpzGhost.natOf_taggedWord MpzGhost.ofExtent m bound, fun _ _ h => nomatch h⟩

/-- Prepare a measured count and literal in their actual argument order.
Both operands are tagged and can be read in the previous caller memory. -/
theorem startAt (base : Memory.State) {a : k.Source} {src obj : Block} {m : Memory.State}
    (ok : Checked i l k ty fs) (fits : k.Fits a)
    (path : Link l.reader.field m src obj) (holds : k.Holds a m obj)
    (front back : List Value) (left : l.reader.arg.before.length = front.length)
    (right : l.reader.arg.after.length = back.length) :
    NaturalOperands.PreparedFrom i l.suffix ty
      (l.suffix.pick (k.count a) l.lit.value.toNat) (l.suffix.pick l.lit.value.toNat (k.count a))
      (front ++ .pointer src .zero :: back) base m := by
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  have params : i.function.parameters = l.reader.arg.before ++
      (l.reader.arg.argument, object) :: l.reader.arg.after := by
    rw [ok.shape]
    rfl
  obtain ⟨locals, ts, body, entry⟩ := Laws.functionEntry_nonempty p rt i.function
    (front ++ .pointer src .zero :: back) m ok.distinct
    (fun param member => byValueType_of_byValue
      (List.all_eq_true.mp ok.byval param.2 (List.mem_map_of_mem member)))
    (by simp [params, left, right])
  have arg := initialRead entry (params.symm ▸ Keep.middle (model := clightModel p rt)
    left l.reader.arg.argument (.pointer src .zero) l.reader.arg.after back) (fun _ => rfl)
  obtain ⟨_, ready, active, size, pre, measure⟩ :=
    read (rest := l.lit.setup (l.suffix.tail ty)) ok.ready fits path holds entry arg
  obtain ⟨mem, latest, frame, x, y, lit, setup⟩ := l.lit.prepare (rest := l.suffix.tail ty)
    entry active size ok.fresh ok.dst ok.literal ready
  have count := immediate base (small fits)
  have literal := immediate base (n := l.lit.value.toNat) (by
    have bound := l.lit.value.toNat_lt
    change l.lit.value.toNat < 2 ^ 63
    omega)
  have use : ∃ u v, Reads p rt locals mem l.suffix.first u ∧ Reads p rt locals mem l.suffix.second v ∧
      Numbers.Reads Numbers.nat MpzGhost.ofExtent base u
        (l.suffix.pick (k.count a) l.lit.value.toNat) ∧
      Numbers.Reads Numbers.nat MpzGhost.ofExtent base v
        (l.suffix.pick l.lit.value.toNat (k.count a)) := by
    unfold NaturalOperands.Layout.first NaturalOperands.Layout.second NaturalOperands.Layout.pick
    split
    · exact ⟨_, _, y, x, literal, count⟩
    · exact ⟨_, _, x, y, count, literal⟩
  obtain ⟨_, _, first, second, n, other⟩ := use
  have statement : i.function.body = .label l.reader.arg.start (l.reader.get
      (l.reader.measure (l.lit.setup (l.suffix.tail ty)))) := by
    rw [ok.shape]
    rfl
  refine ⟨locals, ts, body, mem, latest, _, _, entry, frame, first, second, n, other,
    (clightModel p rt).emptyTrace :: (clightModel p rt).emptyTrace :: (pre ++ lit),
    .cons (.internalFunction entry) ?_⟩
  rw [statement]
  exact .cons .label (measure.trans setup)

/-- Prepare the two words with respect to the current entry memory. -/
theorem start {a : k.Source} {src obj : Block} {m : Memory.State}
    (ok : Checked i l k ty fs) (fits : k.Fits a)
    (path : Link l.reader.field m src obj) (holds : k.Holds a m obj)
    (front back : List Value) (left : l.reader.arg.before.length = front.length)
    (right : l.reader.arg.after.length = back.length) :
    NaturalOperands.Prepared i l.suffix ty
      (l.suffix.pick (k.count a) l.lit.value.toNat) (l.suffix.pick l.lit.value.toNat (k.count a))
      (front ++ .pointer src .zero :: back) m :=
  startAt m ok fits path holds front back left right

/-- Run the caller through the final return of the checked numeric operation. -/
theorem total (ok : Checked i l k ty fs) (a : k.Source) (out : MemRep B) (result : B)
    (finish : NaturalOperands.Finishes i l.suffix ty
      (l.suffix.pick (k.count a) l.lit.value.toNat) (l.suffix.pick l.lit.value.toNat (k.count a))
      out result) : Computes i l k a out result := by
  intro fits
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  refine DirectCall.total ok.member ok.closed (inputs p rt l.reader k a fits)
    (fun _ _ h => h) out result ?_
  rintro call ⟨front, src, back, obj, args, left, right, path, holds⟩
  rw [args]
  exact (start ok fits path holds front back left right).finish finish

/-- Return the source comparison of the count and literal. -/
theorem comparison {c : NatComparison} {ids : NatCompareClight.Identifiers}
    (ok : Checked i l k byte [l.callee, ids.compare])
    (domain : c.domain = .nat)
    (test : CompareBranch.Valid i.program i.function ⟨l.callee, l.tmp, l.dst⟩ c ids)
    (a : k.Source) (result : Bool)
    (eqn : NatCompare.natTest c (l.suffix.pick (k.count a) l.lit.value.toNat)
      (l.suffix.pick l.lit.value.toNat (k.count a)) = result) :
    Computes i l k a BinaryTest.answer result :=
  total ok a _ result
    (NaturalOperands.finishComparison domain test (by rw [ok.shape]; rfl) result eqn)

/-- The second operand must be the literal for a bounded shift. -/
theorem guard {op : NatArithClight.Kind} (l : Layout) (k : Kind) (a : k.Source)
    (allowed : NatArith.unrestricted op = true ∨ l.reverse = false) :
    (NatArithRun.kindOp op).Guard
      (l.suffix.pick (k.count a) l.lit.value.toNat) (l.suffix.pick l.lit.value.toNat (k.count a)) := by
  rcases allowed with free | order
  · exact Arithmetic.guard_of_unrestricted free _ _
  have small : l.suffix.pick l.lit.value.toNat (k.count a) < 2 ^ 32 := by
    change (if l.reverse then k.count a else l.lit.value.toNat) < _
    rw [order]
    exact l.lit.value.toNat_lt
  cases op <;> first | exact True.intro | exact .inl small

/-- Return a numerical result computed from the size. A right shift is
admissible when its exponent is the literal. -/
theorem arithmetic {op : NatArithClight.Kind}
    (ok : Checked i l k object fs) (slice : NatArithRun.Slice i.program op)
    (member : (l.callee, .function (.internal (NatArithRun.lp64Function op))) ∈
      i.program.input.definitions)
    (absent : l.callee ∉ (i.function.parameters ++ i.function.variables).map Prod.fst)
    (dst : (l.dst, object) ∈ i.function.parameters ++ i.function.variables)
    (allowed : NatArith.unrestricted op = true ∨ l.reverse = false)
    (a : k.Source) (view : B → Nat) (inj : Function.Injective view) (result : B)
    (eqn : view result = (NatArithRun.kindOp op).apply
      (l.suffix.pick (k.count a) l.lit.value.toNat) (l.suffix.pick l.lit.value.toNat (k.count a))) :
    Computes i l k a
      (DirectCall.projected (Numbers.output Numbers.nat MpzGhost.ofExtent) view inj) result := by
  refine total ok a _ result
    (NaturalOperands.finishArithmetic slice member absent dst (by rw [ok.shape]; rfl)
      (guard l k a allowed) view inj result eqn)

/-- Changing the proposition attached to a decision by an equivalence
leaves the returned Boolean unchanged. -/
theorem decideLift {p q : Prop} [d : Decidable p] (h : p ↔ q) :
    @decide q (decidable_of_iff p h) = decide p := by
  cases d <;> rfl

end CertiLean.EmitC.ObjectMeasure

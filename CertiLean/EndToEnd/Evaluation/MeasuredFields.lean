/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ForwardComparison

/-!
# A measured collection paired with a numerical field

The two distinct object slots of a constructor supply the collection
and an arbitrary natural number, such as a byte position. The constructor
may itself be an object field. The collection satisfies the LP64 layout
bounds. The number can be a tagged word or a live MPZ, with no bound
relative to the collection length.
-/

@[expose] public section

namespace CertiLean.EmitC.ObjectMeasure.Fields

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open Contract (NatComparison)
open NaturalOperands (Slot)

local notation "byte" => ScalarClight.uint8Type

/-- The first projection, when present, leads to the constructor containing
both fields. The size call uses the collection slot of that constructor. -/
structure Layout where
  source : Reader
  collection : Slot
  position : Slot
  different : collection.field ≠ position.field
  reverse : Bool
  callee : Clight.Ident
  tmp : Clight.Ident
  dst : Clight.Ident

/-- Both field projections use this local as their source. -/
def Layout.parent (l : Layout) : Keep.Layout :=
  { l.source.arg with argument := l.source.input }

/-- The size operation reads exactly the collected pointer. -/
def Layout.reader (l : Layout) : Reader :=
  { l.source with arg := l.parent, field := some l.collection }

/-- Once the size has been computed the suffix reads its result and
the other numerical field in the order specified by the call. -/
def Layout.suffix (l : Layout) : NaturalOperands.Layout :=
  let sized := { l.collection with tmp := l.source.tmp, dst := l.source.dst }
  ⟨l.parent, .pair sized l.position l.different, l.reverse, l.callee, l.tmp, l.dst⟩

/-- Two ordered projections followed by a measure and a numeric operation. -/
def Layout.tail (l : Layout) (ty : Clight.CType) : Clight.Statement :=
  l.reader.get <| (l.position.layout l.parent).setup <| l.reader.measure <| l.suffix.tail ty

/-- All variables, including the optional enclosing object, are checked. -/
def Layout.function (l : Layout) (ty : Clight.CType) : Clight.Function where
  returnType := ty
  callingConvention := Clight.defaultCallingConvention
  parameters := l.source.arg.function.parameters
  variables := (l.source.field.toList.map fun f => (f.dst, object)) ++
    [(l.collection.dst, object), (l.position.dst, object), (l.source.dst, object), (l.dst, ty)]
  temporaries := [(l.tmp, ty), (l.source.tmp, object), (l.position.tmp, object),
    (l.collection.tmp, object)] ++ (l.source.field.toList.map fun f => (f.tmp, object))
  body := .label l.source.arg.start (l.source.get (l.tail ty))

/-- Infer names and slot numbers from the candidate layout. The caller
must still prove equality with the entire generated function. -/
def inspect (fn : Clight.Function) (arg : Nat) (outer : Option Nat) (i j : Nat)
    (reverse : Bool) : Option Layout := do
  let base ← Keep.inspect fn arg true
  let .label _ body := fn.body | none
  let (field, vs, ts, tail) ← match outer with
    | none => pure (none, fn.variables, fn.temporaries, body)
    | some k => do
      let .sequence _ tail := body | none
      let (x, _) :: vs := fn.variables | none
      let (t, _) :: ts := fn.temporaries.reverse | none
      if h : k < 256 then
        pure (some (Slot.mk t x ⟨k, h⟩), vs, ts.reverse, tail)
      else none
  let [(x, _), (y, _), (size, _), (dst, _)] := vs | none
  let [(tmp, _), (u, _), (v, _), (w, _)] := ts | none
  let .sequence _ (.sequence _ (.sequence measure (.sequence operation _))) := tail | none
  let .sequence (.sequence _ (.call _ (.variable count _) _)) _ := measure | none
  let .sequence (.sequence _ (.call _ (.variable callee _) _)) _ := operation | none
  let slot (n : Nat) : Option (Fin 256) :=
    if h : n < 256 then some ⟨n, h⟩ else none
  let first : Slot := ⟨w, x, ← slot i⟩
  let last : Slot := ⟨v, y, ← slot j⟩
  if diff : first.field ≠ last.field then
    return ⟨⟨base, field, count, u, size⟩, first, last, diff, reverse, callee, tmp, dst⟩
  else none

/-- The measured object and the numerical operand belong to the same
source constructor. Only the actual selected parameter is constrained. -/
def inputs (p : CheckedProgram) (rt : Interface) (l : Layout)
    (k : Kind) (a : k.Source) (b : Nat) (fits : k.Fits a) : Inputs Unit (ClightCall p rt) where
  Rep _ call := ∃ front src back parent obj v,
    call.arguments = front ++ .pointer src .zero :: back ∧
    l.source.arg.before.length = front.length ∧ l.source.arg.after.length = back.length ∧
    Link l.source.field call.memory src parent ∧
    Link (some l.collection) call.memory parent obj ∧ k.Holds a call.memory obj ∧
    NumericField.Holds .natural call.memory parent l.position.field v b
  covers _ := by
    obtain ⟨m, obj, holds⟩ := place fits
    obtain ⟨t, v, first, live, read⟩ := Numbers.nat.build (Numbers.extent.ready m) b
    have number : Numbers.Reads Numbers.nat MpzGhost.ofExtent t v b := ⟨read, live⟩
    obtain ⟨u, parent, next, valid, data, pos⟩ := NumericField.placeWords l.different
      t (.pointer obj .zero) v trivial (NumericField.canonical (k := .natural) number)
    obtain ⟨final, src, last, path⟩ := link l.source.field u parent
    have collection : Link (some l.collection) u parent obj := ⟨valid, data⟩
    have offset : NumericField.Holds .natural u parent l.position.field v b :=
      ⟨valid, pos, number.preserved Numbers.extent.framed next⟩
    let front := List.replicate l.source.arg.before.length (Value.long 1)
    let back := List.replicate l.source.arg.after.length (Value.long 1)
    exact ⟨⟨front ++ .pointer src .zero :: back, final, .stop⟩, front, src, back, parent, obj,
      v, rfl, (List.length_replicate ..).symm, (List.length_replicate ..).symm, path,
      collection.preserved last, preserved holds (first.trans (next.trans last)),
      offset.preserved last⟩

/-- Every binding and target is checked in this caller, including the
optional enclosing getter and the comparison or arithmetic helpers. -/
structure Checked (i : Closing.Input) (l : Layout) (k : Kind) (ty : Clight.CType)
    (fs : List Clight.Ident) : Prop where
  shape : i.function = l.function ty
  distinct : ((i.function.parameters ++ i.function.variables).map Prod.fst).Nodup
  byval : (i.function.parameters.map Prod.snd).all byValue = true
  outer : l.source.path i
  ready : Ready i l.reader k
  dst : (l.position.dst, object) ∈ i.function.parameters ++ i.function.variables
  sourceLive : l.parent.argument ≠ l.collection.dst
  collectionLive : l.collection.dst ≠ l.position.dst
  positionLive : l.position.dst ≠ l.reader.dst
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: (fs ++ NumericField.helpers)) = true

/-- A total source result on all represented calls under the collection's
LP64 size bound. The numerical field is unrestricted, including MPZ values. -/
def Computes {B : Type} (i : Closing.Input) (l : Layout) (k : Kind) (a : k.Source)
    (b : Nat) (out : MemRep B) (result : B) : Prop :=
  let rt := chosenBase i.program MpzGhost.ofExtent
  ∀ fits, TotalCorrect (clightMemorySystem i.program rt i.function)
    ((inputs i.program rt l k a b fits).atCalls fun _ _ h => h)
    (out.outputs i.program rt) (fun _ => result)

variable {i : Closing.Input} {l : Layout} {ty : Clight.CType} {fs : List Clight.Ident}
  {B : Type} {k : Kind}

/-- Load the parent, when present, and both operands. The second getter
preserves the collection pointer and the size call preserves the position. -/
theorem start {a : k.Source} {b : Nat} {src parent obj : Block} {v : Value} {m : Memory.State}
    (ok : Checked i l k ty fs) (fits : k.Fits a)
    (path : Link l.source.field m src parent)
    (buffer : Link (some l.collection) m parent obj) (holds : k.Holds a m obj)
    (offset : NumericField.Holds .natural m parent l.position.field v b)
    (front back : List Value) (left : l.source.arg.before.length = front.length)
    (right : l.source.arg.after.length = back.length) :
    NaturalOperands.Prepared i l.suffix ty
      (l.suffix.pick (k.count a) b) (l.suffix.pick b (k.count a))
      (front ++ .pointer src .zero :: back) m := by
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  have params : i.function.parameters = l.source.arg.before ++
      (l.source.arg.argument, object) :: l.source.arg.after := by
    rw [ok.shape]
    rfl
  obtain ⟨locals, ts, body, entry⟩ := Laws.functionEntry_nonempty p rt i.function
    (front ++ .pointer src .zero :: back) m ok.distinct
    (fun param member => byValueType_of_byValue
      (List.all_eq_true.mp ok.byval param.2 (List.mem_map_of_mem member)))
    (by simp [params, left, right])
  have arg := initialRead entry (params.symm ▸ Keep.middle (model := clightModel p rt)
    left l.source.arg.argument (.pointer src .zero) l.source.arg.after back) (fun _ => rfl)
  have reach : ∃ current latest, Memory.ActiveLocals p rt locals m current ∧
      Reads p rt locals current l.source.input (.pointer parent .zero) ∧
      ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.executing i.function (l.source.get (l.tail ty)) .stop locals ts body) tr
        (.executing i.function (l.tail ty) .stop locals latest current) := by
    have ready := ok.outer
    unfold Reader.path at ready
    unfold Reader.get Reader.input
    cases hs : l.source.field with
    | none =>
      rw [hs] at path
      have eq : src = parent := path
      subst parent
      exact ⟨body, ts, .ofEntry entry, arg, _, .refl _⟩
    | some f =>
      rw [hs] at ready path
      obtain ⟨inline, getter, dst⟩ := ready
      obtain ⟨live, load⟩ := path
      obtain ⟨_, _, frame, field, _, _, run⟩ := (f.layout l.source.arg).prepareWord
        (rest := l.tail ty) inline getter dst live load trivial entry (.ofEntry entry) arg ts
      exact ⟨_, _, frame, field, _, run⟩
  obtain ⟨_, ts₁, frame, parentRead, tr₁, reachParent⟩ := reach
  obtain ⟨inline, getter, dst⟩ := ok.ready.path
  obtain ⟨live, load⟩ := buffer
  let rest := l.reader.measure (l.suffix.tail ty)
  obtain ⟨_, ts₂, frame₂, objRead, keep, tr₂, getObj⟩ :=
    (l.collection.layout l.parent).prepareWord (rest := (l.position.layout l.parent).setup rest)
      inline getter dst live load trivial entry frame parentRead ts₁
  obtain ⟨_, ts₃, frame₃, posRead, move, tr₃, getPos⟩ :=
    (l.position.layout l.parent).prepare (rest := rest)
      inline getter ok.dst offset entry frame₂ (keep ok.sourceLive parentRead) ts₂
  obtain ⟨mem, latest, last, x, carry, tr₄, measure⟩ :=
    measureFrom (rest := l.suffix.tail ty) ok.ready fits holds entry frame₃
      (move ok.collectionLive objRead) ts₃
  have y := carry ok.positionLive posRead
  have count : Numbers.Reads Numbers.nat MpzGhost.ofExtent m
      (.long (taggedWord (k.count a))) (k.count a) :=
    ⟨MpzGhost.natOf_taggedWord MpzGhost.ofExtent m (small fits), fun _ _ h => nomatch h⟩
  have use : ∃ u v, Reads p rt locals mem l.suffix.first u ∧ Reads p rt locals mem l.suffix.second v ∧
      Numbers.Reads Numbers.nat MpzGhost.ofExtent m u (l.suffix.pick (k.count a) b) ∧
      Numbers.Reads Numbers.nat MpzGhost.ofExtent m v (l.suffix.pick b (k.count a)) := by
    unfold NaturalOperands.Layout.first NaturalOperands.Layout.second NaturalOperands.Layout.pick
    split
    · exact ⟨_, _, y, x, offset.number, count⟩
    · exact ⟨_, _, x, y, count, offset.number⟩
  obtain ⟨_, _, first, second, n, other⟩ := use
  have statement : i.function.body = .label l.source.arg.start (l.source.get (l.tail ty)) := by
    rw [ok.shape]
    rfl
  have steps := reachParent.trans (getObj.trans (getPos.trans measure))
  refine ⟨locals, ts, body, mem, latest, _, _, entry, last, first, second, n, other,
    (clightModel p rt).emptyTrace :: (clightModel p rt).emptyTrace ::
      (tr₁ ++ (tr₂ ++ (tr₃ ++ tr₄))),
    .cons (.internalFunction entry) ?_⟩
  rw [statement]
  exact .cons .label steps

/-- Execute the measured call through its final return. -/
theorem total (ok : Checked i l k ty fs) (a : k.Source) (b : Nat)
    (out : MemRep B) (result : B)
    (finish : NaturalOperands.Finishes i l.suffix ty
      (l.suffix.pick (k.count a) b) (l.suffix.pick b (k.count a)) out result) :
    Computes i l k a b out result := by
  intro fits
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  refine DirectCall.total ok.member ok.closed (inputs p rt l k a b fits)
    (fun _ _ h => h) out result ?_
  rintro call ⟨front, src, back, parent, obj, v, args, left, right, path, buffer, holds, offset⟩
  rw [args]
  exact (start ok fits path buffer holds offset front back left right).finish finish

/-- Either comparison order is checked against the complete source call. -/
theorem comparison {c : NatComparison} {ids : NatCompareClight.Identifiers}
    (ok : Checked i l k byte [l.callee, ids.compare])
    (domain : c.domain = .nat)
    (test : CompareBranch.Valid i.program i.function ⟨l.callee, l.tmp, l.dst⟩ c ids)
    (a : k.Source) (b : Nat) (result : Bool)
    (eqn : NatCompare.natTest c (l.suffix.pick (k.count a) b)
      (l.suffix.pick b (k.count a)) = result) :
    Computes i l k a b BinaryTest.answer result :=
  total ok a b _ result
    (NaturalOperands.finishComparison domain test (by rw [ok.shape]; rfl) result eqn)

/-- The measured value and the second field can be used by any arithmetic
operation whose exponent, if any, needs no additional bound. -/
theorem arithmetic {op : NatArithClight.Kind}
    (ok : Checked i l k object fs) (slice : NatArithRun.Slice i.program op)
    (member : (l.callee, .function (.internal (NatArithRun.lp64Function op))) ∈
      i.program.input.definitions)
    (absent : l.callee ∉ (i.function.parameters ++ i.function.variables).map Prod.fst)
    (dst : (l.dst, object) ∈ i.function.parameters ++ i.function.variables)
    (allowed : NatArith.unrestricted op = true)
    (a : k.Source) (b : Nat) (view : B → Nat) (inj : Function.Injective view) (result : B)
    (eqn : view result = (NatArithRun.kindOp op).apply
      (l.suffix.pick (k.count a) b) (l.suffix.pick b (k.count a))) :
    Computes i l k a b
      (DirectCall.projected (Numbers.output Numbers.nat MpzGhost.ofExtent) view inj) result := by
  exact total ok a b _ result
    (NaturalOperands.finishArithmetic slice member absent dst (by rw [ok.shape]; rfl)
      (Arithmetic.guard_of_unrestricted allowed _ _) view inj result eqn)

end CertiLean.EmitC.ObjectMeasure.Fields

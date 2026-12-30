/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ForwardArithmetic
public import CertiLean.EndToEnd.Evaluation.WordPath

/-!
# Returning the length of a borrowed object

A path of zero or more constructor fields leads to a measured object.
The caller returns the tagged count. An enclosing wrapper can drop other
arguments before entering the caller. Both cases use the same input
relation, size bound and injective view of the source result.
-/

@[expose] public section

namespace CertiLean.EmitC.ObjectMeasure.Returned

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open NaturalOperands (Slot)
open DirectCall (Slots)

/-- An argument, a chain of object slots, and the measure call. -/
structure Layout where
  arg : Keep.Layout
  fields : List Slot
  op : Test

/-- Selection of the source argument before any projections. -/
def Layout.selection (l : Layout) : DirectCall.Layout :=
  ⟨l.arg.function.parameters, [l.arg.argument], l.op.dec, l.arg.start, l.op.dst, l.op.tmp⟩

/-- The measure receives the last word of the getter chain. -/
def Layout.reader (l : Layout) : Reader :=
  ⟨{ l.arg with argument := WordPath.target l.arg l.fields }, none, l.op.dec, l.op.tmp, l.op.dst⟩

/-- Read the local populated by the external call. -/
def Layout.finish (l : Layout) : Clight.Statement :=
  .sequence .skip (.return (some (.variable l.op.dst object)))

/-- The getters precede the call and its result assignment. -/
def Layout.function (l : Layout) : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := l.arg.function.parameters
  variables := (l.fields.map fun f => (f.dst, object)) ++ [(l.op.dst, object)]
  temporaries := (l.op.tmp, object) :: l.fields.reverse.map fun f => (f.tmp, object)
  body := .label l.arg.start (WordPath.statement l.arg (l.reader.measure l.finish) l.fields)

/-- Propose names for the measured argument, getters and result.
The complete generated body must agree with this layout. -/
def inspect (fn : Clight.Function) (arg : Nat) (indices : List Nat) : Option Layout := do
  let base ← Keep.inspect fn arg true
  let (dst, _) :: vs := fn.variables.reverse | none
  let (tmp, _) :: ts := fn.temporaries | none
  _root_.guard (indices.length == vs.length && indices.length == ts.length)
  let fields ← (indices.zip (vs.reverse.zip ts.reverse)).mapM fun (k, (x, _), (t, _)) => do
    if h : k < 256 then return Slot.mk t x ⟨k, h⟩
    none
  let .label _ body := fn.body | none
  let mut rest := body
  for _ in fields do
    let .sequence _ next := rest | none
    rest := next
  let .sequence (.sequence (.sequence _ (.call _ (.variable callee _) _)) _) _ := rest | none
  return ⟨base, fields, ⟨callee, tmp, dst⟩⟩

/-- Only an actual field read requires the inline getter helpers. -/
def Layout.helpers (l : Layout) : List Clight.Ident :=
  if l.fields.isEmpty then [] else NumericField.helpers

/-- The checked caller and external declaration agree on the exact
measurement. All helper names are verified in the same program. -/
structure Checked (i : Closing.Input) (l : Layout) (s : Slots 1) (k : Kind) : Prop where
  shape : i.function = l.function
  distinct : ((i.function.parameters ++ i.function.variables).map Prod.fst).Nodup
  byval : (i.function.parameters.map Prod.snd).all byValue = true
  slots : s.Matches l.selection
  path : WordPath.Ready i l.fields
  ready : Ready i l.reader k
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: l.helpers) = true

/-- Place an object at the end of the path and retain it through entry
to any enclosing frame, including calls with aliased arguments. -/
def Layout.borrow (l : Layout) (k : Kind) (a : k.Source) (fits : k.Fits a) :
    ForwardingTest.Borrowed where
  holds m src := ∃ obj, WordPath.Holds m (.pointer obj .zero) l.fields src ∧ k.Holds a m obj
  covers := by
    obtain ⟨m, obj, holds⟩ := place fits
    obtain ⟨t, src, kept, path⟩ := WordPath.place m (.pointer obj .zero) trivial l.fields
    exact ⟨t, src, obj, path, preserved holds kept⟩
  cast := by rintro _ _ ⟨_, path, _⟩; exact path.canonical trivial
  preserved := by
    rintro _ _ _ ⟨obj, path, holds⟩ ext
    exact ⟨obj, path.preserved ext, ObjectMeasure.preserved holds ext⟩

variable {i : Closing.Input} {l : Layout} {s : Slots 1} {k : Kind} {a : k.Source} {B : Type}

/-- Both a top-level call and an arity-reduced worker release their
locals without disturbing any object that was live on entry. -/
theorem run {src : Value} {xs : List Value} {m : Memory.State}
    (ok : Checked i l s k) (fits : k.Fits a) (select : s.Selects xs [src])
    (data : (l.borrow k a fits).holds m src) :
    let rt := chosenBase i.program MpzGhost.ofExtent
    ∃ final, m.PreservesExistingBlocks final ∧
      ∃ tr, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.calling (.internal i.function) xs .stop m) tr
        (.returning (.long (taggedWord (k.count a))) .stop final) := by
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  obtain ⟨locals, ts, body, entry⟩ := Laws.functionEntry_nonempty p rt i.function xs m ok.distinct
    (fun param member => byValueType_of_byValue
      (List.all_eq_true.mp ok.byval param.2 (List.mem_map_of_mem member))) (by
      rw [ok.shape]
      exact ok.slots.1.trans select.1)
  have params : i.function.parameters = l.selection.parameters := by rw [ok.shape]; rfl
  have passed : DirectCall.Passes p rt i.function.parameters xs [l.arg.argument] [src] := by
    rw [params]
    exact Slots.passes ok.slots select p rt
  cases passed with | cons first _ =>
  have arg := initialRead entry first ((l.borrow k a fits).cast data).cast_eq
  obtain ⟨obj, path, holds⟩ := data
  obtain ⟨_, latest, frame, value, _, tr₁, fields⟩ :=
    WordPath.prepare (arg := l.arg) (rest := l.reader.measure l.finish) ok.path path trivial
      entry (.ofEntry entry) arg ts
  obtain ⟨_, _, active, ⟨_, dst, count⟩, _, tr₂, measure⟩ :=
    measureFrom (rest := l.finish) ok.ready fits holds entry frame value latest
  obtain ⟨final, free, kept⟩ := active.free entry
  have statement : i.function.body =
      .label l.arg.start (WordPath.statement l.arg (l.reader.measure l.finish) l.fields) := by
    rw [ok.shape]
    rfl
  let silent := (clightModel p rt).emptyTrace
  refine ⟨final, kept, silent :: silent :: (tr₁ ++ tr₂ ++ [silent, silent, silent]),
    .cons (.internalFunction entry) ?_⟩
  rw [statement]
  refine .cons .label <| (fields.trans measure).trans <| .cons .sequence <| .cons .skipSequence <|
    .single (.returnSome (.lvalue (.local dst) count) ?_ free)
  have ret : i.function.returnType = object := by rw [ok.shape]; rfl
  rw [ret]
  rfl

/-- The same relation holds with or without a forwarding call. The
collection must fit its LP64 layout, including the element stride and
header for a pointer array. -/
def Computes (i : Closing.Input) (s : Slots 1) (l : Layout) (k : Kind) (a : k.Source)
    (view : B → Nat) (inj : Function.Injective view) (result : B) : Prop :=
  ∀ fits, ForwardArithmetic.Computes i s (l.borrow k a fits)
    (DirectCall.projected MemRep.nat view inj) result

/-- The measured length determines the source result, including proof fields. -/
theorem total (ok : Checked i l s k) (a : k.Source)
    (view : B → Nat) (inj : Function.Injective view) (result : B)
    (eqn : view result = k.count a) : Computes i s l k a view inj result := by
  intro fits
  refine DirectCall.total ok.member ok.closed ((l.borrow k a fits).inputs s i.program _)
    (fun _ _ h => h) (DirectCall.projected MemRep.nat view inj) result ?_
  rintro c ⟨_, select, src, rfl, holds⟩
  obtain ⟨final, _, tr, steps⟩ := run ok fits select holds
  refine ⟨_, final, tr, ?_, steps⟩
  change MemRep.nat.holds final (view result) _
  rw [eqn]
  exact ⟨small fits, rfl⟩

/-- Lift the same execution through a wrapper passing one argument.
Unselected parameters may alias the measured object. -/
theorem forward {j : Closing.Input} {outer : DirectCall.Layout}
    (ok : Checked j l ⟨1, [0], rfl, by decide, rfl⟩ k)
    (wrapper : ForwardArithmetic.Checked i j outer s l.helpers) (a : k.Source)
    (view : B → Nat) (inj : Function.Injective view) (result : B)
    (eqn : view result = k.count a) : Computes i s l k a view inj result := by
  intro fits
  apply ForwardArithmetic.unary wrapper
  intro m caller v holds enter
  obtain ⟨final, kept, _, steps⟩ := run ok fits (xs := [v]) ⟨rfl, rfl⟩
    ((l.borrow k a fits).preserved holds enter)
  refine ⟨final, .long (taggedWord (k.count a)), kept.outside _, fun _ => rfl, ?_, ?_⟩
  · intro t _
    change MemRep.nat.holds t (view result) _
    rw [eqn]
    exact ⟨small fits, rfl⟩
  · intro fn tmp locals temps cont
    exact ⟨_, steps.callReturn tmp fn locals temps cont⟩

end CertiLean.EmitC.ObjectMeasure.Returned

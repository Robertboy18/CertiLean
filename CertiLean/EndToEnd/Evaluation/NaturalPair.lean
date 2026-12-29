/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.MeasurePrefix
public import CertiLean.EndToEnd.Evaluation.NaturalTail
public import CertiLean.EndToEnd.Evaluation.WordPath

/-!
# A natural field or size and a separate natural parameter

The selected parameters can occur anywhere in the caller. A getter path
on the first one leads to a number or a measured object. The second one
may be any natural number and remains readable throughout the prefix.
-/

@[expose] public section

namespace CertiLean.EmitC.NaturalPair

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open NaturalOperands (Slot)
open Contract (NatComparison)
open DirectCall (Slots)

local notation "byte" => ScalarClight.uint8Type

/-- The terminal object supplies an unrestricted Nat or a boxed count. -/
inductive Mode
  | field
  | count (kind : ObjectMeasure.Kind)

/-- Source payload needed by the operation. -/
def Mode.Source : Mode → Type
  | .field => Nat
  | .count k => k.Source

/-- Only a measured collection requires an LP64 size condition. -/
def Mode.Fits : (q : Mode) → q.Source → Prop
  | .field, _ => True
  | .count k, a => k.Fits a

/-- Number passed to the last operation. -/
def Mode.number : (q : Mode) → q.Source → Nat
  | .field, a => a
  | .count k, a => k.count a

/-- The last object has the representation of its actual source payload. -/
def Mode.Holds : (q : Mode) → q.Source → Memory.State → Value → Prop
  | .field, a, m, v => Numbers.Reads Numbers.nat MpzGhost.ofExtent m v a
  | .count k, a, m, v => ∃ b, v = .pointer b .zero ∧ k.Holds a m b

variable {q : Mode} {a : q.Source} {m t : Memory.State} {v : Value}

/-- A real terminal value exists for every admitted payload. -/
theorem Mode.place (fits : q.Fits a) : ∃ m v, q.Holds a m v := by
  cases q with
  | field =>
    obtain ⟨m, v, _, live, read⟩ := Numbers.nat.build (Numbers.extent.ready Memory.empty) a
    exact ⟨m, v, read, live⟩
  | count k =>
    obtain ⟨m, b, h⟩ := ObjectMeasure.place (k := k) (a := a) fits
    exact ⟨m, _, b, rfl, h⟩

/-- The terminal value can be passed as an object. -/
theorem Mode.Holds.canonical (h : q.Holds a m v) : Scalar.CanonicalFor object v := by
  cases q with
  | field => exact NumericField.canonical (k := .natural) h
  | count => obtain ⟨_, rfl, _⟩ := h; trivial

/-- Further allocations preserve the terminal representation. -/
theorem Mode.Holds.preserved (h : q.Holds a m v) (kept : m.PreservesExistingBlocks t) :
    q.Holds a t v := by
  cases q with
  | field => exact Numbers.Reads.preserved h Numbers.extent.framed kept
  | count k =>
    obtain ⟨b, rfl, holds⟩ := h
    exact ⟨b, rfl, ObjectMeasure.preserved holds kept⟩

/-- The first and second selected parameters, optional size call and
the last call. The order consumed by the last call is checked separately. -/
structure Layout where
  arg : Keep.Layout
  fields : List Slot
  other : Clight.Ident
  size : Option Test
  op : Test
  reverse : Bool

/-- A view of the parameter list for the two-position selection proof. -/
def Layout.selection (l : Layout) : DirectCall.Layout :=
  ⟨l.arg.function.parameters, [l.arg.argument, l.other], l.op.dec, l.arg.start, l.op.dst, l.op.tmp⟩

/-- All field projections have already been executed before this read. -/
def Layout.reader (l : Layout) (s : Test) : ObjectMeasure.Reader :=
  ⟨{ l.arg with argument := WordPath.target l.arg l.fields }, none, s.dec, s.tmp, s.dst⟩

/-- The first local is the loaded number itself or the result of the size call. -/
def Layout.source (l : Layout) : Clight.Ident :=
  match l.size with
  | none => WordPath.target l.arg l.fields
  | some s => s.dst

/-- Preserve the actual order of the inputs for noncommutative operations. -/
def Layout.pick {A : Type} (l : Layout) (x y : A) : A :=
  if l.reverse then y else x

/-- The optional size call leads directly to the numerical operation. -/
def Layout.measure (l : Layout) (rest : Clight.Statement) : Clight.Statement :=
  match l.size with
  | none => rest
  | some s => (l.reader s).measure rest

/-- Last call, with both object words in their actual order. -/
def Layout.tail (l : Layout) (ty : Clight.CType) : Clight.Statement :=
  NumberOperation.tail l.op (l.pick l.source l.other) (l.pick l.other l.source) ty

/-- Reconstruct the entire caller, checking every getter and local. -/
def Layout.function (l : Layout) (ty : Clight.CType) : Clight.Function where
  returnType := ty
  callingConvention := Clight.defaultCallingConvention
  parameters := l.arg.function.parameters
  variables := (l.fields.map fun f => (f.dst, object)) ++
    (l.size.toList.map fun s => (s.dst, object)) ++ [(l.op.dst, ty)]
  temporaries := [(l.op.tmp, ty)] ++ (l.size.toList.map fun s => (s.tmp, object)) ++
    (l.fields.reverse.map fun f => (f.tmp, object))
  body := .label l.arg.start (WordPath.statement l.arg (l.measure (l.tail ty)) l.fields)

/-- Recover a candidate layout with the given two parameter positions. -/
def inspect (fn : Clight.Function) (arg other : Nat) (indices : List Nat)
    (measure reverse : Bool) : Option Layout := do
  let base ← Keep.inspect fn arg true
  let (second, _) ← fn.parameters[other]?
  let (dst, _) :: vs := fn.variables.reverse | none
  let (tmp, _) :: ts := fn.temporaries | none
  let .label _ body := fn.body | none
  let mut rest := body
  for _ in indices do
    let .sequence _ more := rest | none
    rest := more
  let (size, vars, temps, tail) ← if measure then do
      let (x, _) :: vars := vs | none
      let (y, _) :: temps := ts | none
      let .sequence (.sequence (.sequence _ (.call _ (.variable id _) _)) _) tail := rest | none
      pure (some (Test.mk id y x), vars, temps, tail)
    else pure (none, vs, ts, rest)
  guard (indices.length == vars.length && indices.length == temps.length)
  let fields ← (indices.zip (vars.reverse.zip temps.reverse)).mapM fun (k, (x, _), (t, _)) => do
    if h : k < 256 then return Slot.mk t x ⟨k, h⟩
    none
  let .sequence (.sequence (.sequence _ (.call _ (.variable op _) _)) _) _ := tail | none
  return ⟨base, fields, second, size, ⟨op, tmp, dst⟩, reverse⟩

/-- The measure mode must resolve to the selected external contract. -/
def Layout.ready (l : Layout) (i : Closing.Input) (q : Mode) : Prop :=
  match q, l.size with
  | .field, none => True
  | .count k, some s => ObjectMeasure.Ready i (l.reader s) k ∧ l.other ≠ s.dst
  | _, _ => False

/-- The caller checks both positions and protects the other parameter
from writes to any of its field or size destinations. -/
structure Checked (i : Closing.Input) (l : Layout) (s : Slots 2) (q : Mode) (ty : Clight.CType)
    (fs : List Clight.Ident) : Prop where
  shape : i.function = l.function ty
  distinct : ((i.function.parameters ++ i.function.variables).map Prod.fst).Nodup
  byval : (i.function.parameters.map Prod.snd).all byValue = true
  slots : s.Matches l.selection
  getters : WordPath.Ready i l.fields
  fresh : l.other ∉ l.fields.map Slot.dst
  measure : l.ready i q
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: fs) = true

/-- A realizable call on two selected parameters. Only their positions
must be different. The two words can alias. -/
def inputs (p : CheckedProgram) (rt : Interface) (l : Layout) (s : Slots 2) (q : Mode)
    (a : q.Source) (b : Nat) (fits : q.Fits a) : Inputs Unit (ClightCall p rt) :=
  s.inputs p rt (fun m vs => ∃ src x y, vs = [src, y] ∧ WordPath.Holds m x l.fields src ∧
    q.Holds a m x ∧ Numbers.Reads Numbers.nat MpzGhost.ofExtent m y b) (by
    obtain ⟨m, x, holds⟩ := Mode.place fits
    obtain ⟨t, y, ext, live, read⟩ := Numbers.nat.build (Numbers.extent.ready m) b
    have rhs : Numbers.Reads Numbers.nat MpzGhost.ofExtent t y b := ⟨read, live⟩
    obtain ⟨u, src, kept, path⟩ := WordPath.place t x holds.canonical l.fields
    exact ⟨u, [src, y], rfl, src, x, y, rfl, path, holds.preserved (ext.trans kept),
      rhs.preserved Numbers.extent.framed kept⟩)

/-- Total source result. Only measured inputs need a bound. -/
def Computes {B : Type} (i : Closing.Input) (l : Layout) (s : Slots 2) (q : Mode)
    (a : q.Source) (b : Nat) (fits : q.Fits a) (out : MemRep B) (result : B) : Prop :=
  let rt := chosenBase i.program MpzGhost.ofExtent
  TotalCorrect (clightMemorySystem i.program rt i.function)
    ((inputs i.program rt l s q a b fits).atCalls fun _ _ h => h)
    (out.outputs i.program rt) (fun _ => result)

variable {i : Closing.Input} {l : Layout} {s : Slots 2} {ty : Clight.CType}
  {fs : List Clight.Ident} {B : Type}

local notation "rt" => chosenBase i.program MpzGhost.ofExtent

/-- Finish preparing the terminal word while preserving the other
parameter. A size call always discharges the tagged count bound. -/
theorem measure {xs locals temps} {x y : Value} {initial current : Memory.State}
    {rest : Clight.Statement} (ready : l.ready i q) (fits : q.Fits a) (holds : q.Holds a m x)
    (entry : Laws.Clight1FunctionEntry i.program rt i.function xs m locals temps initial)
    (frame : Memory.ActiveLocals i.program rt locals m current)
    (arg : Reads i.program rt locals current (WordPath.target l.arg l.fields) x)
    (other : Reads i.program rt locals current l.other y)
    (ts : TempEnvironment (clightModel i.program rt)) :
    ∃ next latest v, Memory.ActiveLocals i.program rt locals m next ∧
      Reads i.program rt locals next l.source v ∧ Reads i.program rt locals next l.other y ∧
      Numbers.Reads Numbers.nat MpzGhost.ofExtent m v (q.number a) ∧
      ∃ tr, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing i.function (l.measure rest) .stop locals ts current) tr
        (.executing i.function rest .stop locals latest next) := by
  unfold Layout.ready at ready
  unfold Layout.measure Layout.source
  cases q with
  | field =>
    cases choice : l.size with
    | none => exact ⟨current, ts, x, frame, arg, other, holds, _, .refl _⟩
    | some => rw [choice] at ready; exact False.elim ready
  | count k =>
    cases choice : l.size with
    | none => rw [choice] at ready; exact False.elim ready
    | some count =>
      rw [choice] at ready
      obtain ⟨ok, neq⟩ := ready
      obtain ⟨b, rfl, content⟩ := holds
      obtain ⟨_, _, active, size, keep, _, run⟩ :=
        ObjectMeasure.measureFrom (r := l.reader count) (k := k) (a := a) (rest := rest)
          ok fits content entry frame arg ts
      exact ⟨_, _, _, active, size, keep neq other,
        ⟨MpzGhost.natOf_taggedWord MpzGhost.ofExtent m (ObjectMeasure.small (k := k) (a := a) fits),
          fun _ _ h => nomatch h⟩, _, run⟩

/-- Enter the actual frame at the two selected positions. After following
the projections and optional size call, use both numbers in call order. -/
theorem total (ok : Checked i l s q ty fs) (a : q.Source) (b : Nat)
    (out : MemRep B) (result : B)
    (finish : NumberOperation.Finishes i l.op (l.pick l.source l.other) (l.pick l.other l.source)
      ty .natural (l.pick (q.number a) b) (l.pick b (q.number a)) out result)
    (fits : q.Fits a) : Computes i l s q a b fits out result := by
  let p := i.program
  refine DirectCall.total ok.member ok.closed (inputs p rt l s q a b fits)
    (fun _ _ h => h) out result ?_
  rintro ⟨xs, m, _⟩ ⟨vs, selection, src, x, y, rfl, path, holds, number⟩
  obtain ⟨locals, ts, initial, entry⟩ := Laws.functionEntry_nonempty p rt i.function xs m
    ok.distinct (fun param member => byValueType_of_byValue
      (List.all_eq_true.mp ok.byval param.2 (List.mem_map_of_mem member))) (by
      rw [ok.shape]
      exact ok.slots.1.trans selection.1)
  have params : i.function.parameters = l.selection.parameters := by rw [ok.shape]; rfl
  have passed : DirectCall.Passes p rt i.function.parameters xs
      [l.arg.argument, l.other] [src, y] := by
    rw [params]
    exact DirectCall.Slots.passes ok.slots selection p rt
  cases passed with | cons first tail =>
  cases tail with | cons second _ =>
  have h := initialRead entry first (path.canonical holds.canonical).cast_eq
  have g := initialRead entry second (NumericField.canonical (k := .natural) number).cast_eq
  obtain ⟨_, ready, frame, arg, keep, tr₁, fields⟩ :=
    WordPath.prepare (arg := l.arg) (rest := l.measure (l.tail ty))
      ok.getters path holds.canonical entry (.ofEntry entry) h ts
  have other := keep (n := l.other)
    (fun f mem eq => ok.fresh (List.mem_map.mpr ⟨f, mem, eq.symm⟩)) g
  obtain ⟨current, latest, v, active, left, right, num, tr₂, run⟩ :=
    measure (rest := l.tail ty) ok.measure fits holds entry frame arg other ready
  have pair : ∃ u v, Reads p rt locals current (l.pick l.source l.other) u ∧
      Reads p rt locals current (l.pick l.other l.source) v ∧
      Numbers.Reads Numbers.nat MpzGhost.ofExtent m u (l.pick (q.number a) b) ∧
      Numbers.Reads Numbers.nat MpzGhost.ofExtent m v (l.pick b (q.number a)) := by
    unfold Layout.pick
    split
    · exact ⟨_, _, right, left, number, num⟩
    · exact ⟨_, _, left, right, num, number⟩
  obtain ⟨_, _, u, w, ha, hb⟩ := pair
  obtain ⟨_, final, output, tr₃, call⟩ := finish entry active u w ha hb latest
  have body : i.function.body = .label l.arg.start
      (WordPath.statement l.arg (l.measure (l.tail ty)) l.fields) := by
    rw [ok.shape]
    rfl
  refine ⟨_, final, (clightModel p rt).emptyTrace :: (clightModel p rt).emptyTrace ::
    (tr₁ ++ (tr₂ ++ tr₃)), output, .cons (.internalFunction entry) ?_⟩
  rw [body]
  exact .cons .label (fields.trans (run.trans call))

/-- Compare a size or field to a natural parameter and return the byte. -/
theorem comparison {c : NatComparison} {ids : NatCompareClight.Identifiers}
    (ok : Checked i l s q byte fs) (domain : c.domain = .nat)
    (test : CompareBranch.Valid i.program i.function l.op c ids)
    (a : q.Source) (b : Nat) (result : Bool)
    (eqn : NatCompare.natTest c (l.pick (q.number a) b) (l.pick b (q.number a)) = result)
    (fits : q.Fits a) : Computes i l s q a b fits BinaryTest.answer result := by
  refine total ok a b _ result ?_ fits
  intro xs m locals temps initial current u v entry frame left right x y latest
  exact NumberOperation.naturalComparison (lhs := l.pick l.source l.other)
    (rhs := l.pick l.other l.source) domain test (by rw [ok.shape]; rfl) result eqn
    entry frame left right x y latest

/-- An unrestricted binary header, on an arbitrary natural field or a
size and a separate arbitrary parameter. No narrowing of either operand. -/
theorem arithmetic {k : NatArithClight.Kind} (ok : Checked i l s q object fs)
    (slice : NatArithRun.Slice i.program k)
    (member : (l.op.dec, .function (.internal (NatArithRun.lp64Function k))) ∈
      i.program.input.definitions)
    (absent : l.op.dec ∉ (i.function.parameters ++ i.function.variables).map Prod.fst)
    (dst : (l.op.dst, object) ∈ i.function.parameters ++ i.function.variables)
    (allowed : NatArith.unrestricted k = true)
    (a : q.Source) (b : Nat) (view : B → Nat) (inj : Function.Injective view) (result : B)
    (eqn : view result = (NatArithRun.kindOp k).apply
      (l.pick (q.number a) b) (l.pick b (q.number a))) (fits : q.Fits a) :
    Computes i l s q a b fits
      (DirectCall.projected (Numbers.output Numbers.nat MpzGhost.ofExtent) view inj) result := by
  refine total ok a b _ result ?_ fits
  intro xs m locals temps initial current u v entry frame left right x y latest
  exact NumberOperation.naturalArithmetic (op := l.op) (lhs := l.pick l.source l.other)
    (rhs := l.pick l.other l.source) slice member absent dst (by rw [ok.shape]; rfl)
    (Arithmetic.guard_of_unrestricted allowed _ _) view inj result eqn
    entry frame left right x y latest

/-- An equality decision on a wrapper has the same answer as equality
of its payload when that payload uniquely determines the wrapper. -/
theorem equal {A : Type} {view : A → Nat} (inj : Function.Injective view)
    (x y : A) (d : Decidable (x = y)) :
    NatCompare.natTest .eq (view x) (view y) = @decide (x = y) d :=
  decide_eq_decide.mpr inj.eq_iff

end CertiLean.EmitC.NaturalPair

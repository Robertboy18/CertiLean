/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.NumberOperation
public import CertiLean.EndToEnd.Evaluation.StoredCall
public import CertiLean.EndToEnd.Evaluation.WordPath

/-!
# A signed operand paired with an initialized constant

An unrestricted integer is supplied by a parameter or a chain of
constructor fields. The second number is the tagged constant from the
proved initializer. Execution includes every projection, the actual
once read, the numerical call and the return in the selected LP64 model.
-/

@[expose] public section

namespace CertiLean.EmitC.StoredOperand

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC.Simulation
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open Source.Model (IntSmall intPayload)
open NaturalOperands (Slot)

local notation "byte" => ScalarClight.uint8Type

/-- Names of the prepared argument, warm read and final numerical call. -/
structure Layout where
  arg : Keep.Layout
  fields : List Slot
  saved : Clight.Ident
  temp : Clight.Ident
  slot : Clight.Ident
  cell : Clight.Ident
  init : Clight.Ident
  op : Test
  reverse : Bool

/-- The actual global identities used by the once-cell certificate. -/
def Layout.site (l : Layout) : WarmBinary.Site :=
  ⟨⟨WordPath.target l.arg l.fields, l.saved, l.op.dst, l.temp, l.op.tmp, l.op.dec⟩,
    l.arg.start, l.slot, l.cell, l.init⟩

/-- Order both names and values in the order chosen by the emitted call. -/
def Layout.pick {A : Type} (l : Layout) (x y : A) : A :=
  if l.reverse then y else x

/-- The first actual object operand. -/
def Layout.left (l : Layout) := l.pick l.site.arg l.saved

/-- The second actual object operand. -/
def Layout.right (l : Layout) := l.pick l.saved l.site.arg

/-- The read and its assignment followed by the final operation. -/
def Layout.read (l : Layout) (ids : OnceHeaderClight.Identifiers) (ty : Clight.CType) :
    Clight.Statement :=
  let get := typedOnceReadCall ids (OnceHeaderClight.objectPointerType ids)
    l.slot l.cell l.init l.temp
  .sequence (.sequence (.sequence .skip get) (WarmBinary.save l.saved l.temp))
    (NumberOperation.tail l.op l.left l.right ty)

/-- The whole caller, including the projections in their original order. -/
def Layout.function (l : Layout) (ids : OnceHeaderClight.Identifiers) (ty : Clight.CType) :
    Clight.Function where
  returnType := ty
  callingConvention := Clight.defaultCallingConvention
  parameters := l.arg.function.parameters
  variables := (l.fields.map fun f => (f.dst, object)) ++ [(l.saved, object), (l.op.dst, ty)]
  temporaries := [(l.op.tmp, ty), (l.temp, object)] ++
    (l.fields.reverse.map fun f => (f.tmp, object))
  body := .label l.arg.start (WordPath.statement l.arg (l.read ids ty) l.fields)

/-- Each projection must have an object slot within the emitted range.
The later shape equation checks all names, indices and calls. -/
def inspect (fn : Clight.Function) (arg : Nat) (indices : List Nat) (reverse : Bool)
    (slot cell init : Clight.Ident) : Option Layout := do
  let base ← Keep.inspect fn arg true
  let (result, _) :: (saved, _) :: vs := fn.variables.reverse | none
  let (tmp, _) :: (temp, _) :: ts := fn.temporaries | none
  guard (indices.length == vs.length && indices.length == ts.length)
  let fields ← (indices.zip (vs.reverse.zip ts.reverse)).mapM fun (k, (x, _), (t, _)) => do
    if h : k < 256 then return Slot.mk t x ⟨k, h⟩
    none
  let .label _ body := fn.body | none
  let mut rest := body
  for _ in fields do
    let .sequence _ more := rest | none
    rest := more
  let .sequence _ (.sequence (.sequence (.sequence _ (.call _ (.variable op _) _)) _) _) :=
    rest | none
  return ⟨base, fields, saved, temp, slot, cell, init, ⟨op, tmp, result⟩, reverse⟩

/-- Checking the actual once helper, its global names and its state offset
is independent of which numerical operation consumes the saved word. -/
structure Checked (i : Closing.Input) (l : Layout) (ids : OnceHeaderClight.Identifiers)
    (ty : Clight.CType) (fs : List Clight.Ident) : Prop where
  shape : i.function = l.function ids ty
  unique : ((i.function.parameters ++ i.function.variables).map Prod.fst).Nodup
  byval : (i.function.parameters.map Prod.snd).all byValue = true
  path : WordPath.Ready i l.fields
  absent : ∀ id ∈ [ids.once, l.slot, l.cell, l.init],
    id ∉ (i.function.parameters ++ i.function.variables).map Prod.fst
  saved : (l.saved, object) ∈ i.function.parameters ++ i.function.variables
  distinct : l.saved ≠ l.site.arg
  separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup
  offset : FieldLayout.structFieldOffset i.program.composites ids.cell.composite ids.cell.state =
    some (Offset.zero, .full)
  once : (ids.once, .function (.internal (OnceHeaderClight.clight1Function ids))) ∈
    i.program.input.definitions
  symbol : ((Global.ofProgram i.program.input).findSymbol l.init).isSome = true
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: fs) = true

variable {i : Closing.Input} {l : Layout} {ids : OnceHeaderClight.Identifiers} {p : CheckedProgram}
  {ty : Clight.CType} {fs : List Clight.Ident} {B : Type} {payload : Nat}

/-- A warm memory extends to a call supplying any signed number, even if
the last field requires an MPZ allocation. Ignored parameters remain free. -/
noncomputable def inputs (l : Layout) (init : ∃ t, StoredCall.Installed p l.site payload t)
    (x : Int) : Inputs Unit (ClightCall p (chosenBase p MpzGhost.ofExtent)) where
  Rep _ call := StoredCall.Installed p l.site payload call.memory ∧
    ∃ front src back v, call.arguments = front ++ src :: back ∧
      l.arg.before.length = front.length ∧ l.arg.after.length = back.length ∧
      WordPath.Holds call.memory v l.fields src ∧
      Numbers.Reads Numbers.int MpzGhost.ofExtent call.memory v x
  covers _ := by
    obtain ⟨m, statics, reserved, allocation, name, initial, memory, warm, member, stored,
      initialized, frontier, loaded⟩ := init
    obtain ⟨t, v, kept, live, value⟩ := Numbers.int.build (Numbers.extent.ready m) x
    have num : Numbers.Reads Numbers.int MpzGhost.ofExtent t v x := ⟨value, live⟩
    obtain ⟨u, src, ext, path⟩ := WordPath.place t v (NumericField.canonical (k := .integer) num)
      l.fields
    let front := List.replicate l.arg.before.length (Value.long 1)
    let back := List.replicate l.arg.after.length (Value.long 1)
    exact ⟨⟨front ++ src :: back, u, .stop⟩,
      ⟨statics, reserved, allocation, name, initial, memory, warm, member, stored, initialized,
        frontier, loaded.trans (kept.trans ext)⟩, front, src, back, v, rfl,
      (List.length_replicate ..).symm, (List.length_replicate ..).symm,
      path, num.preserved Numbers.extent.framed ext⟩

/-- The starting calls have the initialized tagged operand and retainable
integer payload. They impose no magnitude bound on the supplied integer. -/
def Computes (i : Closing.Input) (l : Layout) (payload : Nat)
    (init : ∃ t, StoredCall.Installed i.program l.site payload t)
    (x : Int) (out : MemRep B) (result : B) : Prop :=
  let rt := chosenBase i.program MpzGhost.ofExtent
  TotalCorrect (clightMemorySystem i.program rt i.function)
    ((inputs l init x).atCalls fun _ _ h => h)
    (out.outputs i.program rt) (fun _ => result)

/-- Read the installed constant in the current caller frame. The actual
once call preserves the already loaded argument and all earlier blocks. -/
theorem read {m current initial : Memory.State} {v : Value} {xs : List Value}
    {locals temps latest} {c : Int}
    (ok : Checked i l ids ty fs)
    (installed : StoredCall.Installed i.program l.site (intPayload c) m)
    (entry : Laws.Clight1FunctionEntry i.program (chosenBase i.program MpzGhost.ofExtent)
      i.function xs m locals temps initial)
    (frame : Memory.ActiveLocals i.program (chosenBase i.program MpzGhost.ofExtent)
      locals m current)
    (arg : Reads i.program (chosenBase i.program MpzGhost.ofExtent) locals current l.site.arg v) :
    let p := i.program
    let rt := chosenBase p MpzGhost.ofExtent
    let value := Value.long (taggedWord (intPayload c))
    ∃ assigned, Memory.ActiveLocals p rt locals m assigned ∧
      Reads p rt locals assigned l.site.arg v ∧ Reads p rt locals assigned l.saved value ∧
      ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.executing i.function (l.read ids ty) .stop locals latest current) tr
        (.executing i.function (NumberOperation.tail l.op l.left l.right ty) .stop locals
          (latest.set l.temp value) assigned) := by
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  let value := Value.long (taggedWord (intPayload c))
  obtain ⟨_, _, _, _, _, _, warm, member, stored, initialized, frontier, loaded⟩ := installed
  obtain ⟨block, symbol⟩ := Option.isSome_iff_exists.mp ok.symbol
  obtain ⟨after, kept, once⟩ := warm.taggedStatement (runtime := rt) (caller := i.function)
    (temporary := l.temp) (temps := latest) (locals := locals) member stored
    i.programCertificate.definitionNamesNodup initialized frontier (loaded.trans frame.preserved)
    ok.separated ok.offset ok.once symbol (fun id h => entry.localAbsent (ok.absent id h))
  obtain ⟨dst, loc⟩ := entry.localLookup ok.saved
  obtain ⟨assigned, assign, last⟩ := (frame.afterCall kept).store entry loc (.pointer _ _) value
  have cast : CastedValue (clightModel p rt) object value := fun _ => rfl
  have readback := (Laws.byValueAssignment p rt).byValueReadback (.pointer _ _) cast assign
  refine ⟨assigned, last, ?_, ⟨dst, loc, readback⟩, ?_⟩
  · obtain ⟨b, found, load⟩ := arg
    refine ⟨b, found, Memory.assign_preserves_other_dereference ?_ assign ?_⟩
    · exact fun same => ok.distinct
        (Memory.functionEntry_localBlocksInjective p rt entry loc found same)
    · unfold Memory.dereference
      rw [← kept.dereferenceLocation (frame.allocated.blockValid found)]
      exact load
  let tail := NumberOperation.tail l.op l.left l.right ty
  obtain ⟨_, run⟩ := once (.sequence (WarmBinary.save l.saved l.temp) (.sequence tail .stop))
  exact ⟨_, .cons .sequence <| .cons .sequence <| run.trans <| .cons .skipSequence <|
    .cons (.assign (.local loc) Tactic.ClightSteps.EvalExpr.temp_set_self rfl assign) <|
    .cons .skipSequence (.refl _)⟩

/-- Enter with the full source argument list, follow the selected path and
read the constant before executing the operation in either operand order. -/
theorem total (ok : Checked i l ids ty fs) (c : Int) (small : IntSmall c)
    (init : ∃ t, StoredCall.Installed i.program l.site (intPayload c) t)
    (x : Int) (out : MemRep B) (result : B)
    (finish : NumberOperation.Finishes i l.op l.left l.right ty .integer
      (l.pick x c) (l.pick c x) out result) :
    Computes i l (intPayload c) init x out result := by
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  refine DirectCall.total ok.member ok.closed (inputs l init x)
    (fun _ _ h => h) out result ?_
  rintro ⟨xs, m, _⟩ ⟨installed, front, src, back, v, args, left, right, path, num⟩
  change xs = front ++ src :: back at args
  subst xs
  have params : i.function.parameters = l.arg.before ++
      (l.arg.argument, object) :: l.arg.after := by
    rw [ok.shape]
    rfl
  obtain ⟨locals, ts, initial, entry⟩ := Laws.functionEntry_nonempty p rt i.function
    (front ++ src :: back) m ok.unique
    (fun param member => byValueType_of_byValue
      (List.all_eq_true.mp ok.byval param.2 (List.mem_map_of_mem member)))
    (by simp [params, left, right])
  have shape := NumericField.canonical (k := .integer) num
  have arg := initialRead entry (params.symm ▸ Keep.middle (model := clightModel p rt)
    left l.arg.argument src l.arg.after back) (path.canonical shape).cast_eq
  obtain ⟨_, latest, frame, value, _, tr₁, fields⟩ :=
    WordPath.prepare (arg := l.arg) (rest := l.read ids ty) ok.path path shape entry
      (.ofEntry entry) arg ts
  obtain ⟨assigned, last, first, second, tr₂, once⟩ :=
    read (latest := latest) ok installed entry frame value
  have stored : Numbers.Reads Numbers.int MpzGhost.ofExtent m
      (.long (taggedWord (intPayload c))) c :=
    ⟨Contract.IntArith.intOf_tagged MpzGhost.ofExtent m small, fun _ _ h => nomatch h⟩
  have use : ∃ u v, Reads p rt locals assigned l.left u ∧ Reads p rt locals assigned l.right v ∧
      Numbers.Reads Numbers.int MpzGhost.ofExtent m u (l.pick x c) ∧
      Numbers.Reads Numbers.int MpzGhost.ofExtent m v (l.pick c x) := by
    unfold Layout.left Layout.right Layout.pick
    split
    · exact ⟨_, _, second, first, stored, num⟩
    · exact ⟨_, _, first, second, num, stored⟩
  obtain ⟨_, _, a, b, ha, hb⟩ := use
  obtain ⟨_, final, result, tr₃, run⟩ :=
    finish entry last a b ha hb (latest.set l.temp (.long (taggedWord (intPayload c))))
  have body : i.function.body =
      .label l.arg.start (WordPath.statement l.arg (l.read ids ty) l.fields) := by
    rw [ok.shape]
    rfl
  refine ⟨_, final, (clightModel p rt).emptyTrace :: (clightModel p rt).emptyTrace ::
    (tr₁ ++ (tr₂ ++ tr₃)), result, .cons (.internalFunction entry) ?_⟩
  rw [body]
  exact .cons .label (fields.trans (once.trans run))

/-- Return the numerical value of a signed arithmetic call. The original
caller may have ignored arguments or any number of checked projections. -/
theorem arithmetic {k : IntArithClight.Kind}
    (ok : Checked i l ids object fs) (slice : IntArithRun.SliceCore i.program k)
    (member : (l.op.dec, .function (.internal (IntArithRun.lp64Function k))) ∈
      i.program.input.definitions)
    (absent : l.op.dec ∉ (i.function.parameters ++ i.function.variables).map Prod.fst)
    (dst : (l.op.dst, object) ∈ i.function.parameters ++ i.function.variables)
    (abi : fundefType (.internal (IntArithRun.lp64Function k)) =
      .function [object, object] object Clight.defaultCallingConvention)
    (c : Int) (small : IntSmall c)
    (init : ∃ t, StoredCall.Installed i.program l.site (intPayload c) t)
    (x : Int) (view : B → Int) (inj : Function.Injective view) (result : B)
    (eqn : (IntArithRun.intOp k).eval [l.pick x c, l.pick c x] = some (view result)) :
    Computes i l (intPayload c) init x
      (DirectCall.projected (Numbers.output Numbers.int MpzGhost.ofExtent) view inj) result := by
  refine total ok c small init x _ result ?_
  intro xs m locals temps initial current u v entry frame first second a b latest
  exact NumberOperation.arithmetic (kind := .integer) (t := l.op)
    (left := l.left) (right := l.right) i.programCertificate.definitionNamesNodup
    member absent dst (by rw [ok.shape]; rfl) abi _ _ view inj result
    (fun inputs kept => Arithmetic.signedOutcome k slice eqn inputs kept)
    entry frame first second a b latest

/-- Return a checked signed comparison. The operand order is identical in
the source equation, the call site and the proof of header execution. -/
theorem comparison {op : Contract.NatComparison} {names : NatCompareClight.Identifiers}
    (ok : Checked i l ids byte fs) (domain : op.domain = .int)
    (test : CompareBranch.Valid i.program i.function l.op op names)
    (c : Int) (small : IntSmall c)
    (init : ∃ t, StoredCall.Installed i.program l.site (intPayload c) t)
    (x : Int) (result : Bool) (eqn : op.test (l.pick x c) (l.pick c x) = result) :
    Computes i l (intPayload c) init x BinaryTest.answer result := by
  refine total ok c small init x _ result ?_
  intro xs m locals temps initial current u v entry frame first second a b latest
  exact NumberOperation.signedComparison (left := l.left) (right := l.right) domain test
    (by rw [ok.shape]; rfl) _ _ result eqn entry frame first second a b latest

end CertiLean.EmitC.StoredOperand

/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ForwardComparison

/-!
# Arithmetic through an arity-reduced worker

The wrapper passes one parameter to a worker. Both return a numerical
object which can be freshly allocated or a retained argument. The proof
uses the original caller's heap for the arithmetic contract, protecting
the local blocks of both frames even if an input count changes.
-/

@[expose] public section

namespace CertiLean.EmitC

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement
open ForwardingTest (Borrowed)

namespace ForwardArithmetic

open DirectCall

/-- The actual wrapper and its worker belong to the same program and
agree on the object ABI and selected argument positions. -/
structure Checked (i j : Closing.Input) (l : DirectCall.Layout) (s : Slots 1)
    (fs : List Clight.Ident) : Prop where
  linked : j.program = i.program
  shape : l.Matches object i.function
  slots : s.Matches l
  target : l.callee = j.identifier
  abi : fundefType (.internal j.function) =
    .function (signature l.operands) object Clight.defaultCallingConvention
  entry : EntryCheck.memberCheck j = true
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: j.identifier :: fs) = true

/-- All represented source calls, including those in which a dropped
argument is the same pointer as the selected argument. -/
def Computes {B : Type} (i : Closing.Input) (s : Slots 1) (r : Borrowed)
    (out : MemRep B) (result : B) : Prop :=
  let rt := chosenBase i.program MpzGhost.ofExtent
  TotalCorrect (clightMemorySystem i.program rt i.function)
    ((r.inputs s i.program rt).atCalls fun _ _ h => h)
    (out.outputs i.program rt) (fun _ => result)

/-- Execute the actual wrapper around the worker's numerical outcome. -/
theorem unary {i j : Closing.Input} {l : DirectCall.Layout} {s : Slots 1}
    {fs : List Clight.Ident} {B : Type} (ok : Checked i j l s fs) (r : Borrowed)
    (out : MemRep B) (result : B)
    (inside : ∀ {m body v}, r.holds m v → m.PreservesExistingBlocks body →
      Outcome j.program (.internal j.function) [v] m body out result) :
    Computes i s r out result := by
  let rt := chosenBase i.program MpzGhost.ofExtent
  have found := j.function_mem (of_decide_eq_true ok.entry)
  rw [ok.linked, ← ok.target] at found
  have checked : DirectCall.Checked i l s (.internal j.function) (j.identifier :: fs) :=
    ⟨ok.shape, ok.slots, found, ok.abi, ok.member, ok.closed⟩
  refine DirectCall.total ok.member ok.closed (r.inputs s i.program rt)
    (fun _ _ h => h) out result ?_
  rintro call ⟨_, select, v, rfl, holds⟩
  refine checked.returns out result select ?_ ?_
  · intro w member
    obtain rfl := List.mem_singleton.mp member
    exact (r.cast holds).cast_eq
  · intro body kept
    have run := inside holds kept
    rw [ok.linked] at run
    exact run

end ForwardArithmetic

namespace NaturalOperands

/-- Reuse the preparation and the numerical call of the worker. Its
returning step is lifted to the continuation of the invoking wrapper. -/
theorem PreparedFrom.arithmetic {j : Closing.Input} {l : Layout} {xs : List Value}
    {m caller : Memory.State} {a b : Nat} {k : NatArithClight.Kind}
    (ready : PreparedFrom j l object a b xs m caller)
    (enter : m.PreservesExistingBlocks caller)
    (slice : NatArithRun.Slice j.program k)
    (member : (l.callee, .function (.internal (NatArithRun.lp64Function k))) ∈
      j.program.input.definitions)
    (absent : l.callee ∉ (j.function.parameters ++ j.function.variables).map Prod.fst)
    (dst : (l.dst, object) ∈ j.function.parameters ++ j.function.variables)
    (ret : j.function.returnType = object)
    (safe : (NatArithRun.kindOp k).Guard a b)
    (answer : Nat) (eqn : answer = (NatArithRun.kindOp k).apply a b) :
    Arithmetic.Outcome j.program j.function xs m caller Numbers.nat answer := by
  obtain ⟨_, _, _, current, latest, u, v, entry, frame, left, right, x, y, _, run⟩ := ready
  have abi : fundefType (.internal (NatArithRun.lp64Function k)) =
      .function [object, object] object Clight.defaultCallingConvention := by
    cases k <;> rfl
  have outcome : Arithmetic.Outcome j.program (NatArithRun.lp64Function k)
      [u, v] m current Numbers.nat answer := by
    rw [eqn]
    exact Arithmetic.naturalOutcome slice safe (.cons x (.cons y .nil)) (enter.trans frame.preserved)
  obtain ⟨final, w, preserve, cast, read, _, steps⟩ := NumberOperation.returnArithmetic
    (kind := .natural) (t := ⟨l.callee, l.tmp, l.dst⟩) (left := l.first) (right := l.second)
    slice.namesNodup member absent dst ret abi enter entry frame left right x y outcome latest
  refine ⟨final, w, preserve, cast, read, ?_⟩
  intro fn tmp locals temps cont
  exact ⟨_, (run.trans steps).callReturn tmp fn locals temps cont⟩

/-- A field, literal or pair of fields supplies the worker arguments.
The source result is checked through an injective numerical view. -/
theorem forwardArithmetic {i j : Closing.Input} {l : Layout} {outer : DirectCall.Layout}
    {s : DirectCall.Slots 1} {k : NatArithClight.Kind} {fs : List Clight.Ident} {B : Type}
    (ok : Operation j l k fs)
    (left : l.arg.before = []) (right : l.arg.after = [])
    (wrapper : ForwardArithmetic.Checked i j outer s (fs ++ l.setup.helpers))
    (a b : Nat) (value : l.setup.value b = b)
    (view : B → Nat) (inj : Function.Injective view) (result : B)
    (eqn : view result = (NatArithRun.kindOp k).apply (l.pick a b) (l.pick b a)) :
    ForwardArithmetic.Computes i s (l.borrow j a b)
      (DirectCall.projected (Numbers.output Numbers.nat MpzGhost.ofExtent) view inj) result := by
  apply ForwardArithmetic.unary wrapper
  intro m caller v h enter
  have ready := startFrom ok.checked value h enter [] [] (by rw [left]; rfl) (by rw [right]; rfl)
  exact ready.arithmetic enter ok.slice ok.member ok.absent ok.dst (by rw [ok.checked.shape]; rfl)
    (ok.guard value) _ eqn

end NaturalOperands

namespace ObjectMeasure

/-- A worker may project a collection and operate on its count. Both
frames are released and the source theorem keeps the size bound explicit. -/
theorem forwardArithmetic {i j : Closing.Input} {l : Layout} {k : Kind}
    {outer : DirectCall.Layout} {s : DirectCall.Slots 1} {op : NatArithClight.Kind}
    {fs : List Clight.Ident} {B : Type}
    (ok : Checked j l k object fs) (slice : NatArithRun.Slice j.program op)
    (member : (l.callee, .function (.internal (NatArithRun.lp64Function op))) ∈
      j.program.input.definitions)
    (absent : l.callee ∉ (j.function.parameters ++ j.function.variables).map Prod.fst)
    (dst : (l.dst, object) ∈ j.function.parameters ++ j.function.variables)
    (allowed : NatArith.unrestricted op = true ∨ l.reverse = false)
    (left : l.reader.arg.before = []) (right : l.reader.arg.after = [])
    (wrapper : ForwardArithmetic.Checked i j outer s (fs ++ CompareBranch.Literal.helpers ++
      (if l.reader.field.isSome then NumericField.helpers else [])))
    (a : k.Source) (view : B → Nat) (inj : Function.Injective view) (result : B)
    (eqn : view result = (NatArithRun.kindOp op).apply
      (l.suffix.pick (k.count a) l.lit.value.toNat) (l.suffix.pick l.lit.value.toNat (k.count a))) :
    ∀ fits, ForwardArithmetic.Computes i s (l.reader.borrow j k a fits)
      (DirectCall.projected (Numbers.output Numbers.nat MpzGhost.ofExtent) view inj) result := by
  intro fits
  apply ForwardArithmetic.unary wrapper
  intro m caller v holds enter
  obtain ⟨src, obj, rfl, path, data⟩ := (l.reader.borrow j k a fits).preserved holds enter
  have ready := startAt m ok fits path data [] [] (by rw [left]; rfl) (by rw [right]; rfl)
  exact ready.arithmetic enter slice member absent dst (by rw [ok.shape]; rfl)
    (guard l k a allowed) _ eqn

end ObjectMeasure

end CertiLean.EmitC

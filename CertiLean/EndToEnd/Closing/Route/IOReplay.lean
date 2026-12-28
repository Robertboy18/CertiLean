/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.CellPublication.Replay
public import CertiLean.EndToEnd.Closing.Route.IORequest

/-! # Executing an initializer at a supplied foreign answer

Give a single admitted witness for a scalar request. Every chosen call
must use this answer at exactly the stated input. This produces one
execution and makes no claim that other answers or errors cannot occur.
-/

@[expose] public section

namespace CertiLean.EndToEnd.IOPublication

open Lean CertiLean.Runtime CertiLean.Source CertiLean.Source.Model
open CertiLean.CompCert.V318.Concrete.Runtime (CellUnit)
open CellReplay

/-- A particular answer of an existing row with one visible argument. -/
structure Reply (op : ForeignOp) (size : UInt64) (x : Answer) (gives : ForeignAnswers) : Prop where
  params : op.1.params = [.scalar .usize UInt64.size, .erased]
  scalar : (CallFamily.foreign op).concurrent () = false
  answered : gives.has op.1 [.scalar (.usize size)] x
  typed : op.1.result.Has op.1.strings x
  allowed : op.1.Narrow [.scalar (.usize size)] x
  fits : x.Fits
  fresh : x.kept = []

variable {op : ForeignOp} {size : UInt64} {x : Answer} {gives : ForeignAnswers}

/-- The witnessed answer produces the exact source transition of the
row. The call retains no argument and consumes only a scalar. -/
theorem Reply.step (h : Reply op size x gives) (s : State) (world : Value) :
    let result := x.run [.scalar (.usize size)] s
    (CallFamily.foreign op).Step gives () [.scalar (.usize size), world] s result.1 result.2 := by
  dsimp only
  unfold CallFamily.Step
  rw [h.scalar]
  refine ⟨[.scalar (.usize size)], [.scalar (.usize size)], x, s, s, s, ?_, h.typed,
    ⟨h.answered, h.allowed⟩, h.fits, ?_, ?_, ?_, rfl⟩
  · rw [h.params]
    exact ⟨_, [world], rfl, [], _, [], rfl, rfl,
      ⟨size.toNat, size.toNat_lt, by simp [ScalarKind.of], by simp [ScalarKind.of]⟩,
      world, [], rfl, rfl, rfl, rfl⟩
  · rw [h.fresh]
    exact .nil _
  · rw [ForeignCall.released_eq_nil (by rw [ForeignCall.visible, h.params]; rfl)]
    rfl
  · rw [ForeignCall.given_eq_nil (by rw [ForeignCall.visible, h.params]; rfl)]
    exact .done

/-- One indexed read of an immediate index from the stored byte array. -/
def byteAt (a : Address) (i : Nat) (s : State) : Option (State × Value) := do
  let o ← s.heap a
  let .scalarArray 1 _ _ bytes := o.payload | none
  if i < Model.bound then some (s, .scalar (.uint8 (bytes[i]?.getD 0))) else none

/-- Every replayed read is the existing byte-array rule. -/
theorem byteAt_sound {a : Address} {i : Nat} {s t : State} {v : Value}
    (ran : byteAt a i s = some (t, v)) :
    ByteWriteOp.Step .getBang [.heap a, .tagged i] s t v := by
  obtain ⟨o, read, rest⟩ := Option.bind_eq_some_iff.mp ran
  split at rest <;> try contradiction
  split at rest <;> try contradiction
  cases rest
  exact ⟨a, o, _, _, _, i, rfl, read, by assumption, by assumption, rfl, rfl⟩

/-- Lookup a supplied answer or read its bytes. All other calls retain
the usual reference-aware replay, including its precedence for statics. -/
def responding (op : ForeignOp) (size : UInt64) (x : Answer)
    (stored : Name → Option Value) : Handler State := fun f vs s =>
  match stored f, vs with
  | none, [.scalar (.usize n), _] =>
    if op.1.name = f ∧ n = size then some (x.run [.scalar (.usize n)] s)
    else CellPublication.step true stored f vs s
  | none, [.heap a, .tagged i] =>
    if f = ``ByteArray.get! then byteAt a i s
    else CellPublication.step true stored f vs s
  | _, _ => CellPublication.step true stored f vs s

/-- The replay honors exactly the same foreign relation and local
declarations as the counted source model. -/
theorem responding_sound {u : CellUnit} {stored : Name → Option Value}
    {g : GlobalInfo} (h : Reply op size x gives) (on : u.externs = .tables gives) :
    SoundAt u g stored (responding op size x stored) := by
  intro f vs s t v ran
  have enabled : u.externs.on = true := by rw [on]; rfl
  have other := CellPublication.step_sound (σ := State) (g := g) (u := u) (stored := stored)
  rw [enabled] at other
  unfold responding at ran
  split at ran
  · rename_i n world missing
    split at ran
    · rename_i ok
      obtain ⟨rfl, rfl⟩ := ok
      have same := Option.some.inj ran
      apply closedCall_prim
      unfold layer
      rw [Primitives.withWarmCells_call_other missing, on]
      have run := h.step s world
      rw [same] at run
      exact .inr ⟨.foreign op, (), rfl, run⟩
    · exact other ran
  · rename_i a i missing
    split at ran
    · subst f
      apply closedCall_prim
      unfold layer
      rw [Primitives.withWarmCells_call_other missing, on]
      exact .inr ⟨.fixed .writes, ByteWriteOp.getBang, rfl, byteAt_sound ran⟩
    · exact other ran
  · exact other ran

/-- Execute the recorded code, allowing local helpers to use the same
foreign answer and byte reads. -/
def replay (u : CellUnit) (stored : Name → Option Value) (op : ForeignOp) (size : UInt64)
    (x : Answer) (s : State) : Option (State × Value) :=
  body u stored (invokeUsing u (GlobalInfo.ofDecls u.calls) stored
    (responding op size x stored) u.calls.length) s u.code

/-- A successful replay gives an execution in the original source
semantics, with arbitrary other answers in the runtime. -/
theorem replay_sound {u : CellUnit} {stored : Name → Option Value}
    {s t : State} {v : Value} (h : Reply op size x gives) (on : u.externs = .tables gives)
    (ran : replay u stored op size x s = some (t, v)) :
    Exec (machine u stored) .empty s u.code (.returned v t) :=
  body_sound (invokeUsing_sound (responding_sound h on) _) ran

/-- The surrounding tables cannot extend the domain of UInt64.toNat.
A conversion of a word at least 2^63 has no step even with arbitrary
foreign answers when the name is neither cached nor a local helper. -/
theorem conversion_bound {calls : List (Lean.Compiler.LCNF.Decl .impure)}
    {stored : Name → Option Value} {small : Bool} {g : GlobalInfo} {n : UInt64}
    {s t : State} {v : Value}
    (outside : ∀ d ∈ calls, d.name ≠ ``UInt64.toNat)
    (uncached : stored ``UInt64.toNat = none)
    (call : (model
      (((routePrims (.tables gives) small).withWarmCells stored).closeCallsAt g calls)).call
      ``UInt64.toNat [.scalar (.uint64 n)] s t v) :
    n.toNat < 2 ^ 63 := by
  let p := (routePrims (.tables gives) small).withWarmCells stored
  have ext : p.call ``UInt64.toNat [.scalar (.uint64 n)] s t v :=
    Source.prim_of_closedCall_outside (rt := model (p.withPartialApply g))
      (prim := p.call) (enter := Model.enter) (leave := Model.leave) outside call
  unfold p at ext
  rw [Primitives.withWarmCells_call_other uncached] at ext
  have prim : Prim ``UInt64.toNat [.scalar (.uint64 0)] .empty .empty (.tagged 0) :=
    .uint64ToNat (by decide)
  have other : ``UInt64.toNat ∉ Primitives.tableNames :=
    fun member => Primitives.notMem_primNames_of_mem_tableNames member prim.mem_primNames
  obtain ⟨m, small, eq, _⟩ := Prim.uint64ToNat_inv
    (Primitives.call_of_notMem_tableNames (p := primsAt small) (gives := gives) other ext)
  cases eq
  exact small

end CertiLean.EndToEnd.IOPublication

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Evaluation.Cached.Reader
public import CertiLean.Simulation.Concrete.InternalRun
public import CertiLean.Source.Claim.Represent

/-! # Final-memory total correctness of a warm getter -/

@[expose] public section

namespace CertiLean.EndToEnd.Cached

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Claim

open ClightSemantics

/-- All executions follow an internal path to the same value and final memory.
Each proper prefix has an internal step, which is unique regardless of the runtime. -/
theorem follows {p : CheckedProgram} {rt : Runtime.Interface} {fn : Clight.Function}
    {x : ClightCall p rt} (call : x.continuation.IsCall)
    {q q' : State (clightModel p rt)} {trace : List rt.Trace} {v : Value} {m : Memory.State}
    (path : ClightSemantics.InternalSteps (clightModel p rt) (Clight1FunctionEntry p rt) q trace q')
    (last : q' = .returning v .stop m) :
    (clightMemorySystem p rt fn).Halts x (q.rebase x.continuation) ∧
      ∀ y, (clightMemorySystem p rt fn).Ends x (q.rebase x.continuation) y → y = (v, m) := by
  induction path with
  | refl =>
    subst last
    have final : (clightMemorySystem p rt fn).Final x (.returning v x.continuation m) (v, m) := by
      show _ = _
      rw [Continuation.callContinuation_of_isCall call]
    refine ⟨.final final, ?_⟩
    rintro ⟨w, n⟩ done
    cases done with
    | final eq =>
      change State.returning (model := clightModel p rt) v x.continuation m = .returning w _ n at eq
      exact Prod.ext (State.returning.inj eq).1.symm (State.returning.inj eq).2.2.symm
    | step notFinal => exact (notFinal _ final).elim
  | @cons a b c _ _ internal step _ ih =>
    have same : ∀ z, (clightMemorySystem p rt fn).Step (a.rebase x.continuation) z →
        b.rebase x.continuation = z := by
      rintro _ ⟨_, other⟩
      exact (Step.unique (stepFunctional p rt)
        (fun h => internal ((State.callsExternal_rebase _ _).mp h))
        (step.rebase call) other).2
    obtain ⟨halts, unique⟩ := ih last
    refine ⟨.step ⟨_, _, step.rebase call⟩ (fun z toZ => same z toZ ▸ halts), ?_⟩
    intro y done
    cases done with
    | final eq =>
      change a.rebase x.continuation = State.returning _ x.continuation.callContinuation _ at eq
      rw [Continuation.callContinuation_of_isCall call] at eq
      cases a <;> try contradiction
      next w rest n =>
        have done := Continuation.eq_stop_of_rebase_eq (State.returning.inj eq).2.1
        subst rest
        exact (Step.not_returning_stop step).elim
    | step _ next rest => exact unique y ((same _ next).symm ▸ rest)

/-- Any argument-free call from a specified memory, at stop or in a caller frame. -/
def callsFrom (program : CheckedProgram) (rt : Runtime.Interface) (m : Memory.State) :
    Inputs Unit (ClightCall program rt) where
  Rep _ x := x.arguments = [] ∧ x.memory = m ∧ x.continuation.IsCall
  covers _ := ⟨⟨[], m, .stop⟩, rfl, rfl, trivial⟩

/-- An arbitrary runtime executes a warm read internally. A representation stable
under allocation of the two local frames therefore reads back in the final memory. -/
theorem Getter.total {input : Closing.Input} {read : input.ObjectColdRead}
    {label dest tmp : Clight.Ident} {skip : Bool}
    (getter : Getter read label dest tmp skip) (rt : Runtime.Interface)
    {m : Memory.State} {slot cell root : Block}
    (slotSymbol : (Global.ofProgram input.program.input).findSymbol read.slot = some slot)
    (cellSymbol : (Global.ofProgram input.program.input).findSymbol read.cell = some cell)
    (slotValid : m.validBlock slot) (cellValid : m.validBlock cell)
    (ready : m.load .int32 cell 0 = some (.int 1))
    (cached : m.load .int64 slot 0 = some (.pointer root Offset.zero))
    {A : Type} {rep : MemRep A} {a : A}
    (stable : ∀ last, m.PreservesExistingBlocks last →
      rep.holds last a (.pointer root Offset.zero)) :
    TotalCorrect (clightMemorySystem input.program rt input.function)
      (callsFrom input.program rt m)
      (rep.outputs input.program rt) (fun _ => a) := by
  obtain ⟨last, _, kept, steps⟩ :=
    getter.run rt.silent slotSymbol cellSymbol slotValid cellValid ready cached
  have path := Concrete.InternalSteps.ofSilent (program := input.program) (runtime := rt) steps
  have all := fun (k : Continuation (clightModel input.program rt)) (call : k.IsCall) =>
    follows (fn := input.function) (x := ⟨[], m, k⟩) call path
      (v := .pointer root Offset.zero) (m := last) rfl
  constructor
  · rintro _ ⟨args, mem, k⟩ ⟨ha, hm, call⟩ y run
    change args = [] at ha
    change mem = m at hm
    subst args mem
    rw [(all k call).2 y run]
    exact stable last kept
  · rintro _ ⟨args, mem, k⟩ ⟨ha, hm, call⟩
    change args = [] at ha
    change mem = m at hm
    subst args mem
    exact (all k call).1

end CertiLean.EndToEnd.Cached

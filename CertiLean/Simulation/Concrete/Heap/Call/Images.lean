/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Cell.Locals

/-!
# The images of the closed calls, by levels

The claim that the closed calls of a module have C runs is proved by induction over the closed
calls (`Source.closedCall_induction`), whose body case sees the calls of the callee's body only as
the calls of some relation `R` that has the claim. A call beside the reuse cell of a reset block
gets its C run from the run of its image in the compact state, a call that is not a call of `R`.
So the induction carries the images, by levels: a call at level `n + 1` has its images at level
`n`. Its image with other locals, without a cell at `CellOut` (the frame law of `StepFrameKeep`)
and under a renaming on `dom` (the renaming law of `HeapRenames`). A level is enough: the images
of a body run under `R` are body runs under the images of the calls of `R`, one level down.

* `CallImages base n`: the calls of `base` whose images down to `n` levels are calls of `base`.
* `CallImages.toBase`, `CallImages.succ`, `CallImages.le`: a call at a level is a call of `base`
  and at every level below.
* `CallImages.of_step`: the steps of a relation that runs with any locals and has the frame and
  renaming laws into itself are at every level, for every base that holds them.
* `closedCall_callImages`: every closed call of a program, over primitives whose let primitives,
  reference effects and calls have the three laws, is at every level of the claim `T` with the
  closed call, when the primitive calls have `T` and every body run whose calls are at the level
  `depth` of the claim with the closed call has `T`.
* `Source.Model.prims_closeCallsAt_callImages`: the closed calls over the modeled externs are at
  every level of themselves.

It holds for every program, primitives, claim, level, callee, argument list and states.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean (FVarId)
open Lean.Compiler.LCNF (Decl Code)

/-- `CallImages base n callee arguments state state' result`: a call of `base` whose images down
to `n` levels are calls of `base`. At `n + 1`: the call is a call of `base`; with any locals in
place of those of its two states it is at level `n`; from a state at `CellOut` for a cell that no
argument names, it runs at level `n` from the state without the cell to a state without the cell
that gives its outcome with the object put back (the frame law `StepFrameKeep`); and from every
state related to its state by a renaming on `dom`, on arguments with their addresses in `dom`, it
runs at level `n` on the renamed arguments to the renamed result and a related state (the
renaming law `HeapRenames`). -/
def CallImages (base : Lean.Name → List Value → State → State → Value → Prop) :
    Nat → Lean.Name → List Value → State → State → Value → Prop
  | 0 => base
  | n + 1 => fun callee arguments state state' result =>
      base callee arguments state state' result ∧
      (∀ locals : FVarId → Option Value,
        CallImages base n callee arguments { state with locals } { state' with locals } result) ∧
      (∀ (cell : Address) (object : HeapObject), state.CellOut cell object →
        (∀ value ∈ arguments, value ≠ .heap cell) →
        ∃ erased', CallImages base n callee arguments (state.eraseObject cell) erased' result ∧
          erased'.heap cell = none ∧ state.next ≤ erased'.next ∧
          state' = { erased' with heap := erased'.heap.insert cell object } ∧
          (∀ fvarId, state'.read fvarId = state.read fvarId) ∧ result ≠ .heap cell ∧
          state'.CellOut cell object) ∧
      (∀ ⦃rename : Address → Address⦄ ⦃dom : Address → Prop⦄ ⦃right : State⦄,
        State.HeapRenamedOn rename dom state right → (∀ value ∈ arguments, value.SupportIn dom) →
        ∃ right', CallImages base n callee (arguments.map (Value.rename rename)) right right'
            (result.rename rename) ∧
          State.HeapRenamedOn rename dom state' right' ∧ result.SupportIn dom)

namespace CallImages

variable {base : Lean.Name → List Value → State → State → Value → Prop}

/-- A call at a level of `CallImages base` is a call of `base`, for every base and level. -/
theorem toBase : ∀ {n : Nat} {callee : Lean.Name} {arguments : List Value} {state state' : State}
    {result : Value}, CallImages base n callee arguments state state' result →
      base callee arguments state state' result
  | 0, _, _, _, _, _, call => call
  | _ + 1, _, _, _, _, _, call => call.1

/-- A call at a level of `CallImages base` is at the level below, for every base and level. -/
theorem succ : ∀ {n : Nat} {callee : Lean.Name} {arguments : List Value} {state state' : State}
    {result : Value}, CallImages base (n + 1) callee arguments state state' result →
      CallImages base n callee arguments state state' result
  | 0, _, _, _, _, _, call => call.1
  | _ + 1, _, _, _, _, _, call =>
      ⟨call.1, fun locals => succ (call.2.1 locals),
        fun cell object out away =>
          let ⟨erased', image, rest⟩ := call.2.2.1 cell object out away
          ⟨erased', succ image, rest⟩,
        fun _ _ _ renamed support =>
          let ⟨right', image, rest⟩ := call.2.2.2 renamed support
          ⟨right', succ image, rest⟩⟩

/-- A call at a level of `CallImages base` is at every level below, for every base. -/
theorem le {m n : Nat} (below : m ≤ n) {callee : Lean.Name} {arguments : List Value}
    {state state' : State} {result : Value}
    (call : CallImages base n callee arguments state state' result) :
    CallImages base m callee arguments state state' result := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le below
  clear below
  induction k with
  | zero => exact call
  | succ k ih => exact ih (succ (n := m + k) call)

/-- **The steps of a relation with the three laws are at every level**, for every base that holds
them: the steps of `step` that run with any locals (`CallIgnoresLocals`), have the frame law into
themselves (`CallFrameKeep`) and the renaming law into themselves (`HeapRenames`) are at every
level of `CallImages base`, for every relation, base and level. -/
theorem of_step {step : Lean.Name → List Value → State → State → Value → Prop}
    (into : ∀ ⦃callee arguments state state' result⦄, step callee arguments state state' result →
      base callee arguments state state' result)
    (locals : CallIgnoresLocals step) (frame : CallFrameKeep step step)
    (renames : ∀ callee, HeapRenames (step callee)) :
    ∀ (n : Nat) {callee : Lean.Name} {arguments : List Value} {state state' : State}
      {result : Value}, step callee arguments state state' result →
        CallImages base n callee arguments state state' result
  | 0, _, _, _, _, _, run => into run
  | n + 1, callee, arguments, state, state', result, run =>
      ⟨into run, fun fields => of_step into locals frame renames n (locals run fields),
        fun cell object out away =>
          let ⟨erased', erasedRun, rest⟩ :=
            frame callee arguments state state' result cell object out away run
          ⟨erased', of_step into locals frame renames n erasedRun, rest⟩,
        fun _ _ _ renamed support =>
          let ⟨right', renamedRun, rest⟩ := renames callee renamed support run
          ⟨right', of_step into locals frame renames n renamedRun, rest⟩⟩

end CallImages

/-- **Every closed call is at every level of the claim with the closed call**, for every program,
primitives whose let primitives, reference effects and calls have the frame and renaming laws and
whose calls run with any locals, claim `T` and level `depth`: when every primitive call has `T`
(`prim`) and every terminating run of a body of `P` under a call relation whose calls are at the
level `depth` of `T` with the closed call has `T` (`body`), every closed call of `P` is at every
level of `T` with the closed call. By `Source.closedCall_induction`, and in the body case by
induction on the level: the image of a body run under `R` with other locals is the same run; its
image without the cell is the run under the images of the calls of `R` (`bindParams_frameKeep`,
`Exec.frameKeep`), and so is its image under a renaming (`bindParams_heapRenamedOn`,
`Exec.heapRenamedOn`), one level down. -/
theorem closedCall_callImages {P : List (Decl .impure)} {primitives : Primitives}
    (frameLets : primitives.LetFrame) (frameRefs : primitives.ReferenceEffectFrame)
    (renameLets : primitives.LetHeapRenaming)
    (renameRefs : primitives.ReferenceEffectHeapRenaming)
    (locals : CallIgnoresLocals primitives.call)
    (frame : CallFrameKeep primitives.call primitives.call)
    (renames : ∀ callee, HeapRenames (primitives.call callee))
    {T : Lean.Name → List Value → State → State → Value → Prop} (depth : Nat)
    (prim : ∀ ⦃callee arguments state state' result⦄,
      primitives.call callee arguments state state' result →
        T callee arguments state state' result)
    (body : ∀ R : Lean.Name → List Value → State → State → Value → Prop,
      (∀ ⦃callee arguments state state' result⦄, R callee arguments state state' result →
        CallImages (fun callee arguments state state' result =>
            Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
                Source.Model.leave callee arguments state state' result ∧
              T callee arguments state state' result)
          depth callee arguments state state' result) →
      ∀ d ∈ P, ∀ code, d.value = .code code → ∀ arguments state entry result final,
        bindParams (model primitives) d.params.toList arguments (Source.Model.enter state) =
          some entry →
        Exec (Source.withCall (model primitives) R) .empty entry code (.returned result final) →
        T d.name arguments state (Source.Model.leave state final) result)
    {callee : Lean.Name} {arguments : List Value} {state state' : State} {result : Value}
    (call : Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
      Source.Model.leave callee arguments state state' result) (n : Nat) :
    CallImages (fun callee arguments state state' result =>
        Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
            Source.Model.leave callee arguments state state' result ∧
          T callee arguments state state' result)
      n callee arguments state state' result := by
  let base : Lean.Name → List Value → State → State → Value → Prop :=
    fun callee arguments state state' result =>
      Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
          Source.Model.leave callee arguments state state' result ∧
        T callee arguments state state' result
  have bodies : ∀ (n : Nat) (R : Lean.Name → List Value → State → State → Value → Prop),
      (∀ ⦃callee arguments state state' result⦄, R callee arguments state state' result →
        CallImages base (depth + n) callee arguments state state' result) →
      ∀ d ∈ P, ∀ code, d.value = .code code → ∀ arguments state entry result final,
        bindParams (model primitives) d.params.toList arguments (Source.Model.enter state) =
          some entry →
        Exec (Source.withCall (model primitives) R) .empty entry code (.returned result final) →
        CallImages base n d.name arguments state (Source.Model.leave state final) result := by
    intro n
    induction n with
    | zero =>
        intro R inner d member code value arguments state entry result final bound run
        have closed := Source.exec_mono
          (c := by
            exact Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
              Source.Model.leave)
          (by intro _ _ _ _ _ step; exact (inner step).toBase.1) run
        exact ⟨Source.closedCall_body member value bound closed,
          body R inner d member code value arguments state entry result final bound run⟩
    | succ n ih =>
        intro R inner d member code value arguments state entry result final bound run
        have lower : ∀ ⦃callee arguments state state' result⦄,
            R callee arguments state state' result →
              CallImages base (depth + n) callee arguments state state' result :=
          fun _ _ _ _ _ step => (inner step).succ
        refine ⟨(ih R lower d member code value arguments state entry result final bound
          run).toBase, fun fields => ?_, ?_, ?_⟩
        · exact ih R lower d member code value arguments { state with locals := fields } entry
            result final bound run
        · intro cell object out away
          have outEnter : State.CellOut (Source.Model.enter state) cell object :=
            ⟨out.lookup, out.belowNext, out.edges, out.synchronous⟩
          have localsEnter :
              ∀ fvarId, State.read (Source.Model.enter state) fvarId ≠ some (Value.heap cell) :=
            fun _ equal => nomatch (equal : (none : Option Value) = some (Value.heap cell))
          obtain ⟨bound', out₀, locals₀⟩ :=
            bindParams_frameKeep (call := R) (call' := CallImages base (depth + n)) _ _ _ _
              outEnter localsEnter away ((Source.bindParams_withCall _ _ _ _).trans bound)
          obtain ⟨erased', run', gone, below, final_eq, away', out'⟩ :=
            Exec.frameKeep (call' := CallImages base (depth + n)) frameLets frameRefs
              (fun _ _ _ _ _ _ _ out away step => (inner step).2.2.1 _ _ out away) run rfl out₀
              locals₀
          subst final_eq
          exact ⟨Source.Model.leave (State.eraseObject state cell) erased',
            ih (CallImages base (depth + n)) (fun _ _ _ _ _ step => step) d member code value
              arguments _ _ result erased'
              ((Source.bindParams_withCall (rt := model primitives)
                (CallImages base (depth + n)) _ _ _).symm.trans bound') run',
            gone,
            Nat.le_trans (Nat.le_of_eq (bindParams_next _ _ _ _
              ((Source.bindParams_withCall _ _ _ _).trans bound)).symm) below,
            rfl, fun _ => rfl, away',
            ⟨out'.lookup, out'.belowNext, out'.edges, out'.synchronous⟩⟩
        · intro rename dom right renamed support
          obtain ⟨right₀, bound', renamed₀⟩ :=
            bindParams_heapRenamedOn (call := R) (call' := CallImages base (depth + n)) _ _ _ _ _
              renamed.enter support ((Source.bindParams_withCall _ _ _ _).trans bound)
          obtain ⟨right₁, run', renamed₁, kept⟩ :=
            Exec.heapRenamedOn (call' := CallImages base (depth + n)) renameLets renameRefs
              (by
                intro _ _ _ _ _ _ _ _ renamed support step
                exact (inner step).2.2.2 renamed support) run rfl renamed₀
          exact ⟨Source.Model.leave right right₁,
            ih (CallImages base (depth + n)) (fun _ _ _ _ _ step => step) d member code value _
              right _ _ _ ((Source.bindParams_withCall (rt := model primitives)
                (CallImages base (depth + n)) _ _ _).symm.trans bound') run',
            renamed.leave renamed₁, kept⟩
  refine Source.closedCall_induction (rt := model primitives)
    (T := fun callee arguments state state' result =>
      ∀ n, CallImages base n callee arguments state state' result) ?_ ?_ call n
  · intro callee arguments state state' result step n
    exact CallImages.of_step (fun _ _ _ _ _ step => ⟨Source.closedCall_prim step, prim step⟩)
      locals frame renames n step
  · intro R _ inner d member code value arguments state entry result final bound run n
    exact bodies n R (fun _ _ _ _ _ step => inner _ _ _ _ _ step (depth + n)) d member code value
      arguments state entry result final bound run

end CertiLean.Runtime

namespace CertiLean.Source.Model

open CertiLean.Runtime

/-- **The closed calls over the modeled externs are at every level of themselves**, for every
program, every arities of the partial applications and every level: they run with any locals
(`prims_closeCallsAt_ignoresLocals`) and have the frame law (`closedCall_frameKeep`) and the
renaming law (`prims_closeCallsAt_heapRenames`) into themselves. -/
theorem prims_closeCallsAt_callImages (globals : GlobalInfo)
    (P : List (Lean.Compiler.LCNF.Decl .impure)) (n : Nat) {callee : Lean.Name}
    {arguments : List Value} {state state' : State} {result : Value}
    (run : (prims.closeCallsAt globals P).call callee arguments state state' result) :
    CallImages (prims.closeCallsAt globals P).call n callee arguments state state' result :=
  CallImages.of_step (fun _ _ _ _ _ step => step) (prims_closeCallsAt_ignoresLocals globals P)
    (closedCall_frameKeep (P := P) (prims_letFrame globals) (prims_referenceEffectFrame globals)
      prim_frameKeep)
    (prims_closeCallsAt_heapRenames globals P) n run

end CertiLean.Source.Model

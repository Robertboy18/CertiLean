/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Inline.Concrete

/-!
# Header bodies with loops and assigned locals

Some `static inline` functions of `lean.h` keep their state in local variables and loop, such as
`lean_uint8_log2`: `uint8_t res = 0; while (a >= 2) { res++; a /= 2; } return res;`. In Clight1,
before SimplLocals, the parameter `a` and the variable `res` live in memory, so the body assigns
memory and `execStmt?` (`Header.Inline.Eval`), which keeps the memory fixed, does not cover it.
This module gives the big-step relation of such bodies and proves it sound once:

* `Runs model locals returnType s temps memory o`: the statement `s` runs from the temporaries
  `temps` and the memory `memory` to the outcome `o` (`LoopOutcome`: normal, `break`,
  `continue` or the value returned, each with the temporaries and the memory at its end), with
  `skip`, `break`, `continue`, `setTemp`, the assignment of a local variable `x` of type `t`
  (`.assign (.variable x t) e`), `sequence`, `ifThenElse`, `loop` and `return` of an expression,
  read by the expression relation `EvalExpr` of the model. `while (e) s` is CompCert's
  `loop (sequence (ifThenElse e skip break) s) skip`.
* `Runs.sound`: a run is reached by `Steps` from the statement under every continuation: the
  `skip`, `break` or `continue` state at its end, or the returning state after the locals are
  freed, for every model `model`.
* `Runs.frame`: at the concrete model (`Concrete.clightModel`), a run keeps the local-allocation
  invariant (`Memory.LocalAllocationInvariant`) and preserves the blocks of a memory in which no
  local block is valid.
* `computes_of_runs`: the call of a function returns `v` (`Computes`) when, after every Clight1
  function entry, its body runs to the return of `v`. The memory after the body is freed by the
  exact `free_list` of the locals, and the final memory preserves every block of the incoming
  memory.
-/

namespace LeanCodegen.Runtime.Header.Inline

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.ClightSemantics

variable (model : Model)

/-- The end of a statement run (`Runs`): it completes normally, by `break` or by `continue` with
the temporaries `temps` and the memory `memory`, or it returns `value` (already cast to the return
type) with the memory `memory` before the locals are freed. -/
inductive LoopOutcome where
  | normal (temps : TempEnvironment model) (memory : model.Memory)
  | break (temps : TempEnvironment model) (memory : model.Memory)
  | continue (temps : TempEnvironment model) (memory : model.Memory)
  | returned (value : model.Value) (memory : model.Memory)

variable {model}

/-- The memory at the end of a run. -/
def LoopOutcome.memory : LoopOutcome model → model.Memory
  | .normal _ memory | .break _ memory | .continue _ memory | .returned _ memory => memory

variable (model)

/-- The big-step runs of the statements of a header body with the locals `locals` and the return
type `returnType`: `skip`, `break`, `continue`, `setTemp`, the assignment of a local variable,
`sequence`, `ifThenElse`, `loop` and `return` of an expression. A loop runs its body; after a
normal or `continue` end of the body it runs the increment and, after a normal end of the
increment, the loop again; a `break` of the body or of the increment ends the loop normally. -/
inductive Runs (locals : LocalEnvironment model) (returnType : Clight.CType) :
    Clight.Statement → TempEnvironment model → model.Memory → LoopOutcome model → Prop where
  | skip {temps memory} : Runs locals returnType .skip temps memory (.normal temps memory)
  | break {temps memory} : Runs locals returnType .break temps memory (.break temps memory)
  | continue {temps memory} :
      Runs locals returnType .continue temps memory (.continue temps memory)
  | setTemp {temps memory x e v} (eval : EvalExpr model locals temps memory e v) :
      Runs locals returnType (.setTemp x e) temps memory (.normal (temps.set x v) memory)
  | assign {temps memory memory' x t e block v w}
      (lookup : locals x = some (block, t))
      (eval : EvalExpr model locals temps memory e v)
      (cast : model.cast v e.typeOf t memory = some w)
      (assign : model.assign t memory block model.zeroOffset model.fullBitfield w memory') :
      Runs locals returnType (.assign (.variable x t) e) temps memory (.normal temps memory')
  | sequence {first second temps memory temps' memory' o}
      (head : Runs locals returnType first temps memory (.normal temps' memory'))
      (tail : Runs locals returnType second temps' memory' o) :
      Runs locals returnType (.sequence first second) temps memory o
  | sequenceBreak {first second temps memory temps' memory'}
      (head : Runs locals returnType first temps memory (.break temps' memory')) :
      Runs locals returnType (.sequence first second) temps memory (.break temps' memory')
  | sequenceContinue {first second temps memory temps' memory'}
      (head : Runs locals returnType first temps memory (.continue temps' memory')) :
      Runs locals returnType (.sequence first second) temps memory (.continue temps' memory')
  | sequenceReturn {first second temps memory v memory'}
      (head : Runs locals returnType first temps memory (.returned v memory')) :
      Runs locals returnType (.sequence first second) temps memory (.returned v memory')
  | ifThenElse {condition thenBranch elseBranch temps memory v decision o}
      (eval : EvalExpr model locals temps memory condition v)
      (bool : model.boolValue v condition.typeOf memory = some decision)
      (branch : Runs locals returnType (if decision then thenBranch else elseBranch) temps
        memory o) :
      Runs locals returnType (.ifThenElse condition thenBranch elseBranch) temps memory o
  | returnSome {e temps memory v w}
      (eval : EvalExpr model locals temps memory e v)
      (cast : model.cast v e.typeOf returnType memory = some w) :
      Runs locals returnType (.return (some e)) temps memory (.returned w memory)
  | loopBreak {body increment temps memory temps' memory'}
      (run : Runs locals returnType body temps memory (.break temps' memory')) :
      Runs locals returnType (.loop body increment) temps memory (.normal temps' memory')
  | loopReturn {body increment temps memory v memory'}
      (run : Runs locals returnType body temps memory (.returned v memory')) :
      Runs locals returnType (.loop body increment) temps memory (.returned v memory')
  | loopNext {body increment temps memory o₁ temps₁ memory₁ temps₂ memory₂ o}
      (run : Runs locals returnType body temps memory o₁)
      (next : o₁ = .normal temps₁ memory₁ ∨ o₁ = .continue temps₁ memory₁)
      (step : Runs locals returnType increment temps₁ memory₁ (.normal temps₂ memory₂))
      (rest : Runs locals returnType (.loop body increment) temps₂ memory₂ o) :
      Runs locals returnType (.loop body increment) temps memory o
  | loopIncrementBreak {body increment temps memory o₁ temps₁ memory₁ temps₂ memory₂}
      (run : Runs locals returnType body temps memory o₁)
      (next : o₁ = .normal temps₁ memory₁ ∨ o₁ = .continue temps₁ memory₁)
      (step : Runs locals returnType increment temps₁ memory₁ (.break temps₂ memory₂)) :
      Runs locals returnType (.loop body increment) temps memory (.normal temps₂ memory₂)
  | loopIncrementReturn {body increment temps memory o₁ temps₁ memory₁ v memory₂}
      (run : Runs locals returnType body temps memory o₁)
      (next : o₁ = .normal temps₁ memory₁ ∨ o₁ = .continue temps₁ memory₁)
      (step : Runs locals returnType increment temps₁ memory₁ (.returned v memory₂)) :
      Runs locals returnType (.loop body increment) temps memory (.returned v memory₂)

variable {model}

/-- What a run promises from the state `start`, under the continuation `k` of the function
`function` with the locals `locals`: steps to the `skip`, `break` or `continue` state with the
temporaries and the memory at the end, or, for every memory after freeing the locals from the
memory at the return, steps to the state returning the value to the call continuation of `k`. -/
def RunReaches (entry : FunctionEntry model) (function : Clight.Function)
    (locals : LocalEnvironment model) (k : Continuation model)
    (start : ClightSemantics.State model) : LoopOutcome model → Prop
  | .normal temps memory =>
    ∃ traces, Steps model entry start traces (.executing function .skip k locals temps memory)
  | .break temps memory =>
    ∃ traces, Steps model entry start traces (.executing function .break k locals temps memory)
  | .continue temps memory =>
    ∃ traces, Steps model entry start traces
      (.executing function .continue k locals temps memory)
  | .returned v memory =>
    ∀ memory', model.freeLocals (model.blocksOfLocals locals) memory memory' →
      ∃ traces, Steps model entry start traces (.returning v k.callContinuation memory')

/-- `RunReaches` is preserved by prepending steps. -/
theorem RunReaches.prepend {entry : FunctionEntry model} {function : Clight.Function}
    {locals : LocalEnvironment model} {k : Continuation model}
    {start middle : ClightSemantics.State model}
    {traces : List model.Trace} {o : LoopOutcome model}
    (pre : Steps model entry start traces middle)
    (h : RunReaches entry function locals k middle o) :
    RunReaches entry function locals k start o := by
  cases o with
  | normal temps memory =>
    obtain ⟨tr, steps⟩ := h
    exact ⟨_, pre.trans steps⟩
  | «break» temps memory =>
    obtain ⟨tr, steps⟩ := h
    exact ⟨_, pre.trans steps⟩
  | «continue» temps memory =>
    obtain ⟨tr, steps⟩ := h
    exact ⟨_, pre.trans steps⟩
  | returned v memory =>
    intro memory' hfree
    obtain ⟨tr, steps⟩ := h memory' hfree
    exact ⟨_, pre.trans steps⟩

/-- From the body of a loop that ends normally or by `continue`, the steps to the increment. -/
theorem RunReaches.toIncrement {entry : FunctionEntry model} {function : Clight.Function}
    {locals : LocalEnvironment model} {k : Continuation model} {body increment : Clight.Statement}
    {start : ClightSemantics.State model} {o₁ : LoopOutcome model} {temps : TempEnvironment model}
    {memory : model.Memory}
    (h : RunReaches entry function locals (.loopBody body increment k) start o₁)
    (next : o₁ = .normal temps memory ∨ o₁ = .continue temps memory) :
    ∃ traces, Steps model entry start traces
      (.executing function increment (.loopIncrement body increment k) locals temps memory) := by
  rcases next with rfl | rfl
  · obtain ⟨tr, steps⟩ := h
    exact ⟨_, steps.trans (.single .skipLoopBody)⟩
  · obtain ⟨tr, steps⟩ := h
    exact ⟨_, steps.trans (.single .continueLoopBody)⟩

/-- A run of the statement `s` from the temporaries `temps` and the memory `memory` in the
function `function` is reached (`RunReaches`) from the state executing `s`, under every
continuation `k`. -/
theorem Runs.sound {entry : FunctionEntry model} {function : Clight.Function}
    {locals : LocalEnvironment model} {s : Clight.Statement} {temps : TempEnvironment model}
    {memory : model.Memory} {o : LoopOutcome model}
    (h : Runs model locals function.returnType s temps memory o) (k : Continuation model) :
    RunReaches entry function locals k (.executing function s k locals temps memory) o := by
  induction h generalizing k with
  | skip => exact ⟨[], .refl _⟩
  | «break» => exact ⟨[], .refl _⟩
  | «continue» => exact ⟨[], .refl _⟩
  | setTemp eval => exact ⟨_, .single (.setTemp eval)⟩
  | assign lookup eval cast assign =>
    exact ⟨_, .single (.assign (EvalLValue.local lookup) eval cast assign)⟩
  | sequence _ _ ih₁ ih₂ =>
    obtain ⟨tr, steps⟩ := ih₁ (.sequence _ k)
    exact RunReaches.prepend (.cons .sequence (steps.trans (.single .skipSequence))) (ih₂ k)
  | sequenceBreak _ ih =>
    obtain ⟨tr, steps⟩ := ih (.sequence _ k)
    exact ⟨_, .cons .sequence (steps.trans (.single .breakSequence))⟩
  | sequenceContinue _ ih =>
    obtain ⟨tr, steps⟩ := ih (.sequence _ k)
    exact ⟨_, .cons .sequence (steps.trans (.single .continueSequence))⟩
  | sequenceReturn _ ih =>
    intro memory' hfree
    obtain ⟨tr, steps⟩ := ih (.sequence _ k) memory' hfree
    exact ⟨_, .cons .sequence steps⟩
  | ifThenElse eval bool _ ih =>
    exact RunReaches.prepend (.single (.ifThenElse eval bool)) (ih k)
  | returnSome eval cast =>
    intro memory' hfree
    exact ⟨_, .single (.returnSome eval cast hfree)⟩
  | loopBreak _ ih =>
    obtain ⟨tr, steps⟩ := ih (.loopBody _ _ k)
    exact ⟨_, .cons .loop (steps.trans (.single .breakLoopBody))⟩
  | loopReturn _ ih =>
    intro memory' hfree
    obtain ⟨tr, steps⟩ := ih (.loopBody _ _ k) memory' hfree
    exact ⟨_, .cons .loop steps⟩
  | loopNext _ next _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨tr₁, steps₁⟩ := (ih₁ (.loopBody _ _ k)).toIncrement next
    obtain ⟨tr₂, steps₂⟩ := ih₂ (.loopIncrement _ _ k)
    exact RunReaches.prepend
      (.cons .loop (steps₁.trans (steps₂.trans (.single .skipLoopIncrement)))) (ih₃ k)
  | loopIncrementBreak _ next _ ih₁ ih₂ =>
    obtain ⟨tr₁, steps₁⟩ := (ih₁ (.loopBody _ _ k)).toIncrement next
    obtain ⟨tr₂, steps₂⟩ := ih₂ (.loopIncrement _ _ k)
    exact ⟨_, .cons .loop (steps₁.trans (steps₂.trans (.single .breakLoopIncrement)))⟩
  | loopIncrementReturn _ next _ ih₁ ih₂ =>
    intro memory' hfree
    obtain ⟨tr₁, steps₁⟩ := (ih₁ (.loopBody _ _ k)).toIncrement next
    obtain ⟨tr₂, steps₂⟩ := ih₂ (.loopIncrement _ _ k) memory' hfree
    exact ⟨_, .cons .loop (steps₁.trans steps₂)⟩

section Concrete

open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws

/-- At the concrete model, a run keeps the local-allocation invariant and preserves the blocks of
a memory `earlier` in which no block of a local is valid. -/
theorem Runs.frame {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {locals : LocalEnvironment (clightModel program runtime)} {returnType : Clight.CType}
    {s : Clight.Statement} {temps : TempEnvironment (clightModel program runtime)}
    {memory : Memory.State} {o : LoopOutcome (clightModel program runtime)}
    (h : Runs (clightModel program runtime) locals returnType s temps memory o)
    {earlier : Memory.State}
    (fresh : ∀ {x block t}, locals x = some (block, t) → ¬ earlier.validBlock block)
    (preserved : earlier.PreservesExistingBlocks memory)
    (invariant : Memory.LocalAllocationInvariant program.composites locals memory) :
    earlier.PreservesExistingBlocks o.memory ∧
      Memory.LocalAllocationInvariant program.composites locals o.memory := by
  induction h with
  | skip | «break» | «continue» | setTemp _ | returnSome _ _ => exact ⟨preserved, invariant⟩
  | assign lookup _ _ assign =>
    exact ⟨preserved.assignLocation (fresh lookup) assign, invariant.assign assign⟩
  | sequence _ _ ih₁ ih₂ =>
    obtain ⟨p, i⟩ := ih₁ preserved invariant
    exact ih₂ p i
  | sequenceBreak _ ih | sequenceContinue _ ih | sequenceReturn _ ih | ifThenElse _ _ _ ih
  | loopBreak _ ih | loopReturn _ ih => exact ih preserved invariant
  | loopNext _ next _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨p₁, i₁⟩ := ih₁ preserved invariant
    rcases next with rfl | rfl <;>
    · obtain ⟨p₂, i₂⟩ := ih₂ p₁ i₁
      exact ih₃ p₂ i₂
  | loopIncrementBreak _ next _ ih₁ ih₂ | loopIncrementReturn _ next _ ih₁ ih₂ =>
    obtain ⟨p₁, i₁⟩ := ih₁ preserved invariant
    rcases next with rfl | rfl <;> exact ih₂ p₁ i₁

/-- After a Clight1 function entry from the memory `initialMemory`, no block of a local is valid
in `initialMemory`. -/
theorem functionEntry_localFresh {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {arguments : List (clightModel program runtime).Value}
    {initialMemory bodyMemory : Memory.State}
    {locals : LocalEnvironment (clightModel program runtime)}
    {temps : TempEnvironment (clightModel program runtime)}
    (entry : FunctionEntry1 (clightModel program runtime) (allocator program runtime) function
      arguments initialMemory locals temps bodyMemory)
    {x : Clight.Ident} {block : Block} {t : Clight.CType} (lookup : locals x = some (block, t)) :
    ¬ initialMemory.validBlock block :=
  Memory.functionEntry_blocksOfLocalsFresh program runtime entry _
    (List.mem_map_of_mem ((locals.elementsLookup x (block, t)).mpr lookup))

/-- The call of the function `function` on `arguments` returns `v` (`Computes`) when, after every
Clight1 function entry into the locals `locals`, the temporaries `temps` and the memory
`bodyMemory`, its body runs to the return of `v` (`Runs`), for a function whose parameter and
variable names are distinct, whose parameters are by-value and which takes as many parameters as
`arguments`. -/
theorem computes_of_runs {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {arguments : List (clightModel program runtime).Value}
    {v : (clightModel program runtime).Value}
    (namesNodup : ((function.parameters ++ function.variables).map Prod.fst).Nodup)
    (byValue : ∀ parameter ∈ function.parameters, ByValueType parameter.2)
    (length_eq : function.parameters.length = arguments.length)
    (body : ∀ initialMemory locals temps bodyMemory,
      FunctionEntry1 (clightModel program runtime) (allocator program runtime) function arguments
        initialMemory locals temps bodyMemory →
      ∃ memory, Runs (clightModel program runtime) locals function.returnType function.body temps
        bodyMemory (.returned v memory)) :
    Computes program runtime function arguments v := by
  intro initialMemory
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    functionEntry_nonempty program runtime function arguments initialMemory namesNodup byValue
      length_eq
  obtain ⟨memory, run⟩ := body initialMemory locals temps bodyMemory entry
  obtain ⟨preserved, invariant⟩ := run.frame (functionEntry_localFresh entry)
    (Memory.functionEntry_preservesExistingBlocks program runtime entry)
    (Memory.functionEntry_localAllocationInvariant program runtime entry)
  obtain ⟨finalMemory, freed⟩ :=
    invariant.freeLocalsExists (Memory.functionEntry_localBlocksInjective program runtime entry)
  refine ⟨finalMemory,
    preserved.freeList (Memory.functionEntry_blocksOfLocalsFresh program runtime entry) freed,
    fun continuation => ?_⟩
  obtain ⟨traces, steps⟩ :=
    run.sound (entry := Clight1FunctionEntry program runtime) continuation finalMemory freed
  exact ⟨_, Steps.internal_function _ _ _ _ _ _ _ _ _ entry steps⟩

end Concrete

end LeanCodegen.Runtime.Header.Inline

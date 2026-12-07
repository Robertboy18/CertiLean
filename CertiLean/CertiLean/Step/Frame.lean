/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Step
import CertiLean.Assign.Entry
import LeanCodegen.Simulation.Concrete.Inline

/-!
# The frame steps: entering an internal function and returning from one

For every checked program, every runtime, every CompCert4Lean global environment `ge` and every
external-call model `xi`: from matching states (`Match`), each step of ours that enters or leaves
a function, given the premises of its constructor (with the function entry
`Laws.Clight1FunctionEntry`, which is `FunctionEntry1` at `allocator`), is one `Clight.step1` with
the empty trace to a matching state. In particular this holds at the runtime `closed` and at
`Clight.globalenv q` of a translation `q` of the program.

* `internalFunction`: entering an internal function is `step_internal_function`, through
  `Assign.function_entry1`.
* `returnNone`, `returnSome` and `skipCall`: freeing the local variables and returning are
  `step_return_0`, `step_return_1` and `step_skip_call`, the frees through `Assign.free_locals`
  (in either order of the locals), the returned value through `Cast.sem_cast_val`, the
  continuation through `Cont.call_cont` and `Cont.isCall`.

Each lemma takes `xi`, the matching hypothesis `hm`, then the premises of our constructor of the
same name, in its order and with its names (`hentry`; `hfree`; `heval`, `hcast`, `hfree`;
`hcall`, `hfree`).
-/

namespace CertiLean.Step

open LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.ClightSemantics (Continuation EvalExpr LocalEnvironment
  TempEnvironment)
open CompCert4Lean.Cfrontend
open CompCert4Lean.Common.ExternalCalls (ExternalCalls)
open CompCert4Lean.Common.Events (E0)
open CompCert4Lean.Flocq.IEEE754.Binary (BinaryNormalizeCertificate)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt (Z.of_nat)

variable [BinaryNormalizeCertificate (Z.of_nat 53) (Z.of_nat 1024)]
  [BinaryNormalizeCertificate (Z.of_nat 24) (Z.of_nat 128)]
  {program : CheckedProgram} {runtime : Runtime.Interface} {ge : Clight.genv}
  {f : Clight.Function} {k : Continuation (clightModel program runtime)}
  {locals : LocalEnvironment (clightModel program runtime)}
  {temps : TempEnvironment (clightModel program runtime)} {memory : Memory.State}
  {s' : Clight.state}

/-- **Entering an internal function**, for every checked program, runtime, `ge` and `xi`: if our
calling state of the internal function `f` with arguments `vs` matches `s'`, and
`Laws.Clight1FunctionEntry` enters `f` from `memory` with `locals`, `temps` and `memory'` (the
premise of our step `internalFunction`), then `Clight.step1` steps from `s'` with the empty trace
to a state that matches our executing state of the body of `f`. -/
theorem internalFunction (xi : ExternalCalls) {vs : List Value} {memory' : Memory.State}
    (hm : Match program ge (.calling (.internal f) vs k memory) s')
    (hentry : Laws.Clight1FunctionEntry program runtime f vs memory locals temps memory') :
    ∃ s₂', Clight.step1 xi ge s' E0 s₂' ∧
      Match program ge (.executing f f.body k locals temps memory') s₂' := by
  cases hm with
  | calling hc hsym hmem hk =>
    obtain ⟨e, le, m', he, hl, ht, h'⟩ := Assign.function_entry1 hc hentry hmem
    exact ⟨_, Clight.step.step_internal_function _ _ _ _ _ _ _ he,
      .executing ⟨hc, hl, ht, hsym, h'⟩ hk⟩

/-- **`return` without a value**, for every checked program, runtime, `ge` and `xi`: if our
executing state of `return` matches `s'` and our freeing of the locals takes `memory` to
`memory'` (the premise of our step `returnNone`), then `Clight.step1` steps from `s'` with the
empty trace to a state that matches our returning state of the undefined value to the call
continuation. -/
theorem returnNone (xi : ExternalCalls) {memory' : Memory.State}
    (hm : Match program ge (.executing f (.return none) k locals temps memory) s')
    (hfree : (clightModel program runtime).freeLocals
      ((clightModel program runtime).blocksOfLocals locals) memory memory') :
    ∃ s₂', Clight.step1 xi ge s' E0 s₂' ∧
      Match program ge (.returning (clightModel program runtime).undefined k.callContinuation
        memory') s₂' := by
  cases hm with
  | executing h hk =>
    obtain ⟨m', hf, h'⟩ := Assign.free_locals h.composites h.locals h.memory hfree
    exact ⟨_, Clight.step.step_return_0 _ _ _ _ _ _ hf,
      .returning h.composites h.symbols h' hk.call_cont⟩

/-- **`skip` at the end of a function body**, for every checked program, runtime, `ge` and `xi`:
if our executing state of `skip` matches `s'`, its continuation is a call continuation, and our
freeing of the locals takes `memory` to `memory'` (the premises of our step `skipCall`), then
`Clight.step1` steps from `s'` with the empty trace to a state that matches our returning state of
the undefined value to that continuation. -/
theorem skipCall (xi : ExternalCalls) {memory' : Memory.State}
    (hm : Match program ge (.executing f .skip k locals temps memory) s')
    (hcall : k.IsCall)
    (hfree : (clightModel program runtime).freeLocals
      ((clightModel program runtime).blocksOfLocals locals) memory memory') :
    ∃ s₂', Clight.step1 xi ge s' E0 s₂' ∧
      Match program ge (.returning (clightModel program runtime).undefined k memory') s₂' := by
  cases hm with
  | executing h hk =>
    obtain ⟨m', hf, h'⟩ := Assign.free_locals h.composites h.locals h.memory hfree
    exact ⟨_, Clight.step.step_skip_call _ _ _ _ _ _ (hk.isCall.mp hcall) hf,
      .returning h.composites h.symbols h' hk⟩

/-- **`return` of a value**, for every checked program, runtime, `ge` and `xi`: if our executing
state of `return a` matches `s'`, `a` evaluates to `v`, `v` casts from the type of `a` to the return
type of `f` as `v'`, and our freeing of the locals takes `memory` to `memory'` (the premises of our
step `returnSome`), then `Clight.step1` steps from `s'` with the empty trace to a state that matches
our returning state of `v'` to the call continuation. -/
theorem returnSome (xi : ExternalCalls) {a : Clight.Expr}
    {v v' : Value} {memory' : Memory.State}
    (hm : Match program ge (.executing f (.return (some a)) k locals temps memory) s')
    (heval : EvalExpr (clightModel program runtime) locals temps memory a v)
    (hcast : (clightModel program runtime).cast v a.typeOf f.returnType memory = some v')
    (hfree : (clightModel program runtime).freeLocals
      ((clightModel program runtime).blocksOfLocals locals) memory memory') :
    ∃ s₂', Clight.step1 xi ge s' E0 s₂' ∧
      Match program ge (.returning v' k.callContinuation memory') s₂' := by
  cases hm with
  | executing h hk =>
    obtain ⟨m', hf, h'⟩ := Assign.free_locals h.composites h.locals h.memory hfree
    have hc := Cast.sem_cast_val (CertiLean.Memory.valid h.memory _).weak hcast
    rw [← Expr.typeof_expr] at hc
    exact ⟨_, Clight.step.step_return_1 _ _ _ _ _ _ _ _ _ (Expr.eval_expr_val h heval) hc hf,
      .returning h.composites h.symbols h' hk.call_cont⟩

end CertiLean.Step

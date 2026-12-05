/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.ExitSeven.Callback
import LeanCodegen.Source.Final

/-!
# The exit status of `ExitSeven`'s `main`

The exit code of `main : IO UInt32 := pure 7`. Under the closed call relation of the recorded
impure declarations on the concrete source model (`Source.Model`):

* `boxedConstant_closedCall`: `main._boxed_const_1` returns `.tagged 7` (`box 7 : UInt32`) and
  leaves the caller's state unchanged;
* `main_exitStatus`: the real `main`, applied to the erased world, returns an `EST.Out.ok`
  constructor around `.tagged 7` on the heap, which is `ExitStatus Model.mainAbi true _ _ 7`: the
  value Lean 4.35's generated `main` passes to `lean_unbox_uint32` is the boxed `7`;
* `boxedConstant_closedCall_inv` and `main_closedCall_ok`: conversely, every closed run of
  `main._boxed_const_1` returns `.tagged 7`, and every closed run of `main` returns that
  `EST.Out.ok` constructor;
* `main_terminates_seven`: `ExitSeven`'s adapted Clight program, run from its initial memory over
  the concrete Clight model of `adaptedProgram` and `runtimeInterface`, terminates with result `7`;
* `main_returns`: `MainReturns` for `ExitSeven`'s `main` from every entry state, from the two
  above: every exit status of a closed run of `main` is `7`, and the program terminates with it.

`withCall_read_write`, `withCall_read_write_inv` and `boxEvaluation_uint32_inv` are the
read-after-write law of the source model's locals under any call relation and the inversion of
`UInt32` boxing.
-/

namespace LeanCodegen.EndToEnd.ExitSeven

open Lean Lean.Compiler.LCNF
open LeanCodegen.Source
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.BackendBridge

/-- Reading a local just written in the concrete source model, under any call relation, returns
the written value. -/
theorem withCall_read_write {c : CallRel Model.rt} (s : Runtime.State) (x : FVarId)
    (v : Runtime.Value) :
    (withCall Model.rt c).read ((withCall Model.rt c).write s x v) x = some v := by
  simp [withCall, Model.rt, Runtime.model, Runtime.State.write, Runtime.State.read]

/-- A read of the local just written, in the concrete source model under any call relation, returns
the written value. -/
theorem withCall_read_write_inv {c : CallRel Model.rt} {s : Runtime.State} {x : FVarId}
    {v w : Runtime.Value}
    (h : (withCall Model.rt c).read ((withCall Model.rt c).write s x v) x = some w) : w = v :=
  Option.some.inj (h.symm.trans (withCall_read_write s x v))

/-- Boxing the scalar `UInt32` `n` leaves the state unchanged and returns the tagged `n`, whatever
the type the box names: every other case of `BoxEvaluation` boxes a different scalar. -/
theorem boxEvaluation_uint32_inv {byteOrder : Runtime.ByteOrder} {type : Expr} {n : UInt32}
    {s s' : Runtime.State} {v r : Runtime.Value}
    (h : Runtime.BoxEvaluation byteOrder type v s s' r) (hv : v = .scalar (.uint32 n)) :
    s' = s ∧ r = .tagged n.toNat := by
  cases h <;> cases hv <;> exact ⟨rfl, rfl⟩

/-- The recorded impure declarations are `main._boxed_const_1` and `main`, with distinct names. -/
theorem localDeclarations_nodup : (recording.localDeclarations.toList.map (·.name)).Nodup := by
  rw [show recording.localDeclarations.toList.map (·.name) = [`main._boxed_const_1, `main] from rfl]
  decide

/-- The closed constant `main._boxed_const_1` (`let _x.1 := 7; let _x.2 := box _x.1; return _x.2`)
returns `.tagged 7` and leaves the caller's state unchanged, in every state. -/
theorem boxedConstant_closedCall (s : Runtime.State) :
    closedCall recording.localDeclarations.toList Model.prim Model.enter Model.leave
      `main._boxed_const_1 [] s s (.tagged 7) := by
  have size : 0 < recording.localDeclarations.size := by decide +kernel
  have name : recording.localDeclarations[0].name = `main._boxed_const_1 := rfl
  have value : recording.localDeclarations[0].value = .code _ := rfl
  rw [← name]
  have run := closedCall_body (rt := Model.rt) (prim := Model.prim) (enter := Model.enter)
    (leave := Model.leave) (vs := []) (s := s) (Array.getElem_mem_toList size) value rfl
    (Exec.letStep (EvalLet.literal Runtime.LiteralEvaluation.uint32)
      (Exec.letStep (EvalLet.box (withCall_read_write _ _ _) Runtime.BoxEvaluation.uint32)
        (Exec.return (withCall_read_write _ _ _))))
  exact run

/-- Every closed run of `main._boxed_const_1` returns `.tagged 7`: its body is the literal `7`, its
`UInt32` box and a return, and none of them can do anything else. -/
theorem boxedConstant_closedCall_inv {s s' : Runtime.State} {r : Runtime.Value}
    (h : closedCall recording.localDeclarations.toList Model.prim Model.enter Model.leave
      `main._boxed_const_1 [] s s' r) : r = .tagged 7 := by
  have size : 0 < recording.localDeclarations.size := by decide +kernel
  have name : recording.localDeclarations[0].name = `main._boxed_const_1 := rfl
  have value : recording.localDeclarations[0].value = .code _ := rfl
  rcases closedCall_cases h with hp | ⟨d, hd, hname, body, hval, s₀, s₁, hb, he, rfl⟩
  · exact absurd (Model.Prim.mem_primNames hp) (by decide)
  · obtain rfl : d = recording.localDeclarations[0] :=
      eq_of_mem_of_name_eq localDeclarations_nodup hd (Array.getElem_mem_toList size)
        (hname.trans name.symm)
    obtain rfl := DeclValue.code.inj (hval.symm.trans value)
    cases hb
    rcases (Exec.let_iff _ _ _ _ _ _).1 he with ⟨s₂, v₂, hv₂, he₂⟩
    have hl := EvalLet.literal_inv hv₂
    rcases (Exec.let_iff _ _ _ _ _ _).1 he₂ with ⟨s₃, v₃, hv₃, he₃⟩
    rcases (EvalLet.box_iff _ _ _ _ _ _ _).1 hv₃ with ⟨w, hread, hbox⟩
    rcases (Exec.return_iff _ _ _ _ _).1 he₃ with ⟨w', hread', hres⟩
    dsimp only at hl hread hbox hread' hres
    change Runtime.LiteralEvaluation _ _ _ _ _ at hl
    cases hl
    obtain rfl := withCall_read_write_inv hread
    obtain ⟨rfl, rfl⟩ := boxEvaluation_uint32_inv hbox rfl
    obtain rfl := withCall_read_write_inv hread'
    cases hres
    rfl

/--
The real `main` of `ExitSeven` (`let _x.2 := main._boxed_const_1; inc[persistent] _x.2;
let _x.3 := ctor_0[EST.Out.ok] _x.2; return _x.3`), applied to the erased world in any state, has
a closed run whose result has exit status `7` for `main : IO UInt32`: an `EST.Out.ok` object (tag
0) whose only field is the boxed `7`. `main_returns` quantifies over these runs; this run shows
that its premise is met.
-/
theorem main_exitStatus (s : Runtime.State) :
    ∃ s' r, closedCall recording.localDeclarations.toList Model.prim Model.enter Model.leave `main
        [Runtime.Value.erased] s s' r ∧ ExitStatus Model.mainAbi true s' r 7 := by
  have size : 1 < recording.localDeclarations.size := by decide +kernel
  have name : recording.localDeclarations[1].name = `main := rfl
  have value : recording.localDeclarations[1].value = .code _ := rfl
  rw [← name]
  refine ⟨_, _, closedCall_body (Array.getElem_mem_toList size) value rfl
    (Exec.letStep (EvalLet.fullApply EvalArgs.nil (boxedConstant_closedCall _))
      (Exec.increment (withCall_read_write _ _ _) (Runtime.Increment.persistent _ _ _ _)
        (Exec.letStep
          (EvalLet.constructor (EvalArgs.cons (EvalArg.fvar (withCall_read_write _ _ _))
            EvalArgs.nil) rfl)
          (Exec.return (withCall_read_write _ _ _))))), ?_⟩
  exact ExitStatus.value ⟨_, _, rfl, Runtime.State.allocateConstructor_lookup _ _ _, rfl, rfl⟩

/-- Every closed run of the real `main`, applied to the erased world, returns an `EST.Out.ok`
constructor around `.tagged 7` on the heap: its body calls `main._boxed_const_1`
(`boxedConstant_closedCall_inv`), marks the result persistent, allocates the constructor and
returns it. -/
theorem main_closedCall_ok {s s' : Runtime.State} {r : Runtime.Value}
    (h : closedCall recording.localDeclarations.toList Model.prim Model.enter Model.leave
      `main [Runtime.Value.erased] s s' r) :
    Model.mainAbi.ok s' r (.tagged 7) := by
  have size : 1 < recording.localDeclarations.size := by decide +kernel
  have name : recording.localDeclarations[1].name = `main := rfl
  have value : recording.localDeclarations[1].value = .code _ := rfl
  rcases closedCall_cases h with hp | ⟨d, hd, hname, body, hval, s₀, s₁, hb, he, rfl⟩
  · exact absurd (Model.Prim.mem_primNames hp) (by decide)
  · obtain rfl : d = recording.localDeclarations[1] :=
      eq_of_mem_of_name_eq localDeclarations_nodup hd (Array.getElem_mem_toList size)
        (hname.trans name.symm)
    obtain rfl := DeclValue.code.inj (hval.symm.trans value)
    cases hb
    rcases (Exec.let_iff _ _ _ _ _ _).1 he with ⟨s₂, v₂, hv₂, he₂⟩
    rcases evalLet_fap_inv hv₂ with ⟨vs, hargs, hcall⟩
    cases hargs
    obtain rfl := boxedConstant_closedCall_inv hcall
    rcases (Exec.increment_iff _ _ _ _ _ _ _ _ _).1 he₂ with ⟨w, s₃, hread, hinc, he₃⟩
    obtain rfl := withCall_read_write_inv hread
    change Runtime.Increment _ _ _ _ _ _ at hinc
    cases hinc
    rcases (Exec.let_iff _ _ _ _ _ _).1 he₃ with ⟨s₄, v₄, hv₄, he₄⟩
    rcases (EvalLet.constructor_iff _ _ _ _ _ _ _).1 hv₄ with ⟨vs, hargs, halloc⟩
    rcases hargs with _ | ⟨harg, hrest⟩
    cases hrest
    obtain rfl := withCall_read_write_inv (EvalArg.fvar_read harg)
    change Runtime.State.allocateConstructor _ _ _ = _ at halloc
    cases halloc
    rcases (Exec.return_iff _ _ _ _ _).1 he₄ with ⟨w', hread', hres⟩
    obtain rfl := withCall_read_write_inv hread'
    cases hres
    exact ⟨_, _, rfl, Runtime.State.allocateConstructor_lookup _ _ _, rfl, rfl⟩

/--
The terminating behaviors of a Clight program over the concrete model of `adaptedProgram` and
`runtimeInterface`, with the function entry `functionEntry1` of the concrete allocator:
`.terminates t code` holds when CompCert's `Terminates` holds with trace `t` and result `code`.
`.diverges` and `.goesWrong` are not read by `MainReturns` and do not hold.
-/
def clightBehaves (program : Clight.ProgramInput) :
    Behavior (clightModel adaptedProgram runtimeInterface).Trace → Prop
  | .terminates t code =>
      Terminates traceAlgebra.toTraceAlgebra
        (clightSemantics (clightModel adaptedProgram runtimeInterface)
          (ClightSemantics.functionEntry1 _ (allocator adaptedProgram runtimeInterface)) program)
        t code
  | .diverges => False
  | .goesWrong => False

/--
ExitSeven's compiled program terminates with exit status 7: the adapted Clight program
`adaptedProgram`, run from its initial memory `initialMemory` in the concrete Clight model of
`adaptedProgram` over `runtimeInterface`, with the function entry `functionEntry1` of the concrete
allocator, has a terminating CompCert behaviour with result `7`.

The run of generated `main` is `initializedRun_exists`, its body execution
`lp64_generatedMainBodyExecution_exists`, which returns the `int` 7, and the process execution
`lp64_adaptedExecutionResourcesOfBody`; `adaptedProgramClightTerminates` turns it into
`Terminates`.
-/
theorem main_terminates_seven :
    ∃ t, Terminates traceAlgebra.toTraceAlgebra
      (clightSemantics (clightModel adaptedProgram runtimeInterface)
        (ClightSemantics.functionEntry1 _ (allocator adaptedProgram runtimeInterface))
        adaptedProgram.input)
      t 7 := by
  obtain ⟨run, returns⟩ :=
    initializedRun_exists
      (adapter.lp64_functionEntryResources importedInitializers header_eq runtimeInterface
        loweringData initialMemory)
      (LeanCodegen.EmitC.GeneratedMainSimulation.wrapperCallContinuation adapter _)
  obtain ⟨body, bodyReturns⟩ :=
    adapter.lp64_generatedMainBodyExecution_exists importedInitializers header_eq
      runtimeInterface loweringData initialMemory run
  exact LeanCodegen.EmitC.BackendComposition.adaptedProgramClightTerminates
    (adapter.lp64_adaptedExecutionResourcesOfBody (checkedExecutable := checkedExecutable)
      importedInitializers header_eq runtimeInterface initialMemory initialMemory_eq body 7
      (returns _ bodyReturns))
    traceAlgebra


/--
`MainReturns` for `ExitSeven`, from every entry state `s`: every closed run of the real `main`
(`recording.localDeclarations`, under `Model.prim` and the frame `Model.frame`), called with the
erased world, whose result has exit status `code` under `Model.mainAbi` (`main : IO UInt32`) gives
a terminating behaviour of the adapted Clight program with exit code `code`.

Every such run returns the `EST.Out.ok` constructor around the boxed `7` (`main_closedCall_ok`), so
`code` is `7` and the error status cannot occur; `main_terminates_seven` is the terminating
behaviour.
-/
theorem main_returns (s : Runtime.State) :
    MainReturns clightBehaves Model.frame Model.prim Model.mainAbi
      recording.localDeclarations.toList `main true s adaptedProgram.input := by
  intro s' r code call status
  obtain ⟨address, object, rfl, lookup, tag, payload⟩ := main_closedCall_ok call
  cases status with
  | value ok =>
      obtain ⟨address', object', same, lookup', -, payload'⟩ := ok
      cases same
      rw [lookup] at lookup'
      cases lookup'
      rw [payload] at payload'
      injection payload' with fields
      injection fields with field
      injection field with seven
      obtain rfl : code = 7 := UInt32.toNat_inj.1 seven.symm
      obtain ⟨t, terminates⟩ := main_terminates_seven
      exact ⟨t, terminates⟩
  | error err =>
      obtain ⟨address', object', e, same, lookup', tag', -⟩ := err
      cases same
      rw [lookup] at lookup'
      cases lookup'
      rw [tag] at tag'
      cases tag'

end LeanCodegen.EndToEnd.ExitSeven

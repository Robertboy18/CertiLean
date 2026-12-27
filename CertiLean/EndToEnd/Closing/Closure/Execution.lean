/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.Accumulator
public import CertiLean.EndToEnd.Closing.Closure.ForwardRoots

/-! # Recovering the arguments of a forwarding call from its execution -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- Scalar bindings write exactly the tags used in the reconstructed frame.
The full application then witnesses successful evaluation of its arguments. -/
theorem ForwardScalars.read (init : ForwardScalars) {prim : CertiLean.Runtime.Primitives}
    {d : LetDecl .impure} {f : Name} {args : Array (Arg .impure)} {k : Code .impure}
    {s last : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (target : d.value = .fap f args)
    (run : Exec (CertiLean.Runtime.model prim) .empty s (init.wrap (.let d k))
      (.returned result last)) :
    ∃ vs, Source.Readback.evalArgs? (CertiLean.Runtime.model prim) (init.frame s) args.toList =
      some vs := by
  induction init generalizing s with
  | done =>
    obtain ⟨_, _, eval, _⟩ := (Exec.let_iff _ _ _ _ _ _).mp run
    rw [target] at eval
    obtain ⟨vs, read, _⟩ := Source.evalLet_fap_inv eval
    exact ⟨vs, Source.Readback.evalArgs?_of_evalArgs read⟩
  | step decl info fields shape scalar rest ih =>
    obtain ⟨later, written, eval, next⟩ := (Exec.let_iff _ _ _ _ _ _).mp run
    rw [shape] at eval
    obtain ⟨_, _, alloc⟩ := (EvalLet.constructor_iff _ _ _ _ _ _ _).mp eval
    obtain ⟨same, boxed⟩ := (CertiLean.Runtime.ConstructorAllocation.scalar_iff scalar).mp alloc
    subst later written
    exact ih next

/-- The caller gives the typed source execution. It determines the forwarded
values and hence the precise roots required for the Clight run. -/
def WrapperExecution (init : ForwardScalars) (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (ids : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (input member : Closing.Input) (args : Array (Arg .impure))
    (code : Name → Value) (closures : Bool)
    (applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (roots : CertiLean.Runtime.State → List CertiLean.Runtime.Value →
      List CertiLean.Runtime.Value) : Prop :=
  let prim := (Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals
    [member.declaration]
  ∀ arguments state entry result last,
    ParametersTyped input.declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model prim) input.declaration.params.toList arguments
      (Source.Model.enter state) = some entry →
    Exec (CertiLean.Runtime.model prim) .empty entry input.code (.returned result last) →
    ∃ vs, Source.Readback.evalArgs? (CertiLean.Runtime.model prim) (init.frame entry) args.toList =
      some vs ∧
    ClosureRootsRun program runtime ids code closures input.function
      (GeneratedValueType · input.declaration.type)
      (nonvoidEntries input.declaration.params.toList arguments) (roots entry vs) state
      (Source.Model.leave state last) result

variable {init : ForwardScalars} {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo}
    {input member : Closing.Input} {args : Array (Arg .impure)} {code : Name → Value}
    {closures : Bool} {keep : Param .impure → Bool} {frame : List FVarId}
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}

/-- Recover the selected roots without a caller proof of the argument permutation. -/
theorem ForwardedRuns.execution (runs : ForwardedRuns init program runtime ids globals input
    member args code keep closures applyClosure) (d : LetDecl .impure) (k : Code .impure)
    (shape : input.code = init.wrap (.let d k)) (target : d.value = .fap member.declaration.name args) :
    WrapperExecution init program runtime ids globals input member args code closures applyClosure
      (fun _ => keptArguments keep member.declaration.params.toList) := by
  intro arguments state entry result last typed bind exec
  obtain ⟨vs, read⟩ := init.read target (shape ▸ exec : Exec _ _ _ (init.wrap (.let d k)) _)
  exact ⟨vs, read, runs arguments state entry result last vs typed bind read trivial exec⟩

/-- The accumulator retains the caller frame in addition to the forwarded values. -/
theorem AccumulatorRuns.execution (runs : AccumulatorRuns init program runtime ids globals frame
    input member args code applyClosure) (d : LetDecl .impure) (k : Code .impure)
    (shape : input.code = init.wrap (.let d k)) (target : d.value = .fap member.declaration.name args) :
    WrapperExecution init program runtime ids globals input member args code true applyClosure
      (fun entry vs => vs ++ frame.filterMap (init.frame entry).read) := by
  intro arguments state entry result last typed bind exec
  obtain ⟨vs, read⟩ := init.read target (shape ▸ exec : Exec _ _ _ (init.wrap (.let d k)) _)
  exact ⟨vs, read, runs arguments state entry result last vs typed bind read trivial exec⟩

/-- Recover the whole wrapper claim for any precondition, including the
registered one. Deterministic readback identifies the caller's roots. -/
theorem WrapperExecution.forward (runs : WrapperExecution init program runtime ids globals input
    member args code closures applyClosure (fun _ => keptArguments keep member.declaration.params.toList))
    (pre) : ClosureWrapperRootsUnder init program runtime ids globals input member args code keep
      closures applyClosure pre := by
  intro arguments state entry result last vs typed bind read _ exec
  obtain ⟨_, eq, run⟩ := runs arguments state entry result last typed bind exec
  cases Option.some.inj (eq.symm.trans read)
  exact run

/-- Recover the accumulator claim with the very same frame and forwarded values. -/
theorem WrapperExecution.accumulator (runs : WrapperExecution init program runtime ids globals input
    member args code true applyClosure (fun entry vs => vs ++ frame.filterMap (init.frame entry).read))
    (pre) : AccumulatorWrapperRootsUnder init program runtime ids globals frame input member args
      code applyClosure pre := by
  intro arguments state entry result last vs typed bind read _ exec
  obtain ⟨_, eq, run⟩ := runs arguments state entry result last typed bind exec
  cases Option.some.inj (eq.symm.trans read)
  exact run

end CertiLean.EndToEnd

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Body.ResetHeldCheck

/-!
# A natural literal among the steps before the reuse switch of a reset block, on examples

`resetHeldStepsWith true` takes a `let n := 3` of a `Nat` literal below `UInt32.size` at an
object type and puts `n` in front of the owned locals; `resetHeldSteps`, which is
`resetHeldStepsWith false`, stops before it. The examples below evaluate both by `rfl` in every
direct context, on closed code with the call check that accepts no call, and
`resetHeldStepsWith_sound` turns the first one into a `ResetHeldReady` fact (its step
`ResetHeldReady.natural`) for every certificate, checked program, runtime, primitives, direct
context, generated function and signatures, given the literal runtime header.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

namespace CertiLeanTest.Heap.ResetHeldNatural

/-- The natural literal `let n := 3` and the release of `m` before `return n`: `n` is owned in
place of `m`, at no cost, in every direct context. -/
theorem natural_release_steps {context : Direct.Context} :
    resetHeldStepsWith true context (fun _ _ => none) { name := `t } { name := `f } [] []
        [{ name := `m }]
        (.let ⟨{ name := `n }, `n, ImpureType.object, .lit (.nat 3)⟩
          (.dec { name := `m } 1 true false none (.return { name := `n }))) =
      ([{ name := `n }], 0, .return { name := `n }) := by
  rfl

/-- Without natural literals the steps stop before the `let`: the owned locals, the cost and the
code are unchanged, in every direct context. -/
theorem natural_stops {context : Direct.Context} :
    resetHeldSteps context (fun _ _ => none) { name := `t } { name := `f } [] [] [{ name := `m }]
        (.let ⟨{ name := `n }, `n, ImpureType.object, .lit (.nat 3)⟩
          (.dec { name := `m } 1 true false none (.return { name := `n }))) =
      ([{ name := `m }], 0,
        .let ⟨{ name := `n }, `n, ImpureType.object, .lit (.nat 3)⟩
          (.dec { name := `m } 1 true false none (.return { name := `n }))) := by
  rfl

/-- A natural literal at `UInt32.size` is not a step, in every direct context. -/
theorem natural_too_large {context : Direct.Context} :
    resetHeldStepsWith true context (fun _ _ => none) { name := `t } { name := `f } [] []
        [{ name := `m }]
        (.let ⟨{ name := `n }, `n, ImpureType.object, .lit (.nat 4294967296)⟩
          (.return { name := `n })) =
      ([{ name := `m }], 0,
        .let ⟨{ name := `n }, `n, ImpureType.object, .lit (.nat 4294967296)⟩
          (.return { name := `n })) := by
  rfl

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {directContext : Direct.Context}

/-- The natural literal and the release meet `ResetHeldReady` before `return n`, from `[m]` to
`[n]`, at cost `0`, for every certificate, checked program, runtime, primitives, direct context,
generated function and signatures, given the literal runtime header. -/
theorem natural_release_ready {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader) :
    ResetHeldReady certified program runtime primitives directContext caller signatures
      { name := `t } { name := `f } [] (.return { name := `n }) [] [{ name := `m }]
      (.let ⟨{ name := `n }, `n, ImpureType.object, .lit (.nat 3)⟩
        (.dec { name := `m } 1 true false none (.return { name := `n }))) [{ name := `n }] 0 :=
  resetHeldStepsWith_sound (fun _ => header) CoveredCallsChecked.none natural_release_steps

end CertiLeanTest.Heap.ResetHeldNatural

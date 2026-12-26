/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.ResetHeldCheck

section

/-!
# A tagged box among the steps before the reuse switch of a reset block, on examples

`resetHeldStepsAt false true` takes a `let y := box x` at `UInt32` and puts `y` in front of the
owned locals; `resetHeldSteps`, which is `resetHeldStepsAt false false`, stops before it, and so
does `resetHeldStepsAt false true` at `UInt64`, whose box allocates. The examples below evaluate
them by `rfl` in every direct context, on closed code with the call check that accepts no call,
and `resetHeldStepsAt_sound` turns the first one into a `ResetHeldReady` fact (its step
`ResetHeldReady.taggedBox`) for every certificate, checked program, runtime, primitives, direct
context, generated function and signatures, given `TaggedBoxFacts`; at the specialized-boxing
extension of a runtime, a built runtime header and the concrete boxes of the primitives
(`TaggedBoxFacts.nonempty_of_build`) the fact needs no other premise.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

namespace CertiLeanTest.Heap.ResetHeldBox

/-- The box `let y := box x` at `UInt32` and the release of `m` before `return y`: `y` is owned in
place of `m`, at no cost, in every direct context. -/
theorem box_release_steps {context : Direct.Context} :
    resetHeldStepsAt false true context (fun _ _ => none) { name := `t } { name := `f } [] []
        [{ name := `m }]
        (.let ⟨{ name := `y }, `y, ImpureType.object, .box ImpureType.uint32 { name := `x }⟩
          (.dec { name := `m } 1 true false none (.return { name := `y }))) =
      ([{ name := `y }], 0, .return { name := `y }) := by
  rfl

/-- Without boxes the steps stop before the `let`: the owned locals, the cost and the code are
unchanged, in every direct context. -/
theorem box_stops {context : Direct.Context} :
    resetHeldSteps context (fun _ _ => none) { name := `t } { name := `f } [] [] [{ name := `m }]
        (.let ⟨{ name := `y }, `y, ImpureType.object, .box ImpureType.uint32 { name := `x }⟩
          (.dec { name := `m } 1 true false none (.return { name := `y }))) =
      ([{ name := `m }], 0,
        .let ⟨{ name := `y }, `y, ImpureType.object, .box ImpureType.uint32 { name := `x }⟩
          (.dec { name := `m } 1 true false none (.return { name := `y }))) := by
  rfl

/-- A box at `UInt64` is not a step, in every direct context. -/
theorem box_untagged {context : Direct.Context} :
    resetHeldStepsAt false true context (fun _ _ => none) { name := `t } { name := `f } [] []
        [{ name := `m }]
        (.let ⟨{ name := `y }, `y, ImpureType.object, .box ImpureType.uint64 { name := `x }⟩
          (.return { name := `y })) =
      ([{ name := `m }], 0,
        .let ⟨{ name := `y }, `y, ImpureType.object, .box ImpureType.uint64 { name := `x }⟩
          (.return { name := `y })) := by
  rfl

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {directContext : Direct.Context}

/-- The box and the release meet `ResetHeldReady` before `return y`, from `[m]` to `[y]`, at cost
`0`, for every certificate, checked program, runtime, primitives, direct context, generated
function and signatures, given `TaggedBoxFacts`. -/
theorem box_release_ready {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (facts : TaggedBoxFacts runtime runtimeHeader primitives) :
    ResetHeldReady certified program runtime primitives directContext caller signatures
      { name := `t } { name := `f } [] (.return { name := `y }) [] [{ name := `m }]
      (.let ⟨{ name := `y }, `y, ImpureType.object, .box ImpureType.uint32 { name := `x }⟩
        (.dec { name := `m } 1 true false none (.return { name := `y }))) [{ name := `y }] 0 :=
  resetHeldStepsAt_sound (naturals := false) nofun (fun _ => facts) CoveredCallsChecked.none
    box_release_steps

/-- The same fact at the specialized-boxing extension of every runtime `base`, at a runtime header
that `Clight1.RuntimeHeader.build` returns and at the concrete boxes of every `primitives`, for
every certificate, checked program, direct context, generated function and signatures. -/
theorem box_release_ready_of_build (base : Runtime.Interface)
    (primitives : CertiLean.Runtime.Primitives) {importedInitializationFunctions : List String}
    (built :
      Clight1.RuntimeHeader.build LP64ClightContext.context importedInitializationFunctions =
        .ok runtimeHeader)
    {caller : Clight.Function}
    {signatures :
      Name → Option (CountedSignature certified program (ScalarBoxingRuntimeLayer.extend base))} :
    ResetHeldReady certified program (ScalarBoxingRuntimeLayer.extend base)
      primitives.withConcreteBoxing directContext caller signatures
      { name := `t } { name := `f } [] (.return { name := `y }) [] [{ name := `m }]
      (.let ⟨{ name := `y }, `y, ImpureType.object, .box ImpureType.uint32 { name := `x }⟩
        (.dec { name := `m } 1 true false none (.return { name := `y }))) [{ name := `y }] 0 :=
  (TaggedBoxFacts.nonempty_of_build base primitives built).elim box_release_ready

end CertiLeanTest.Heap.ResetHeldBox

end

section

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

end

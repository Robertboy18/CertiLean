/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.SelfTailCheck
import CertiLean.Simulation.Concrete.SelfTail.Module
import CertiLeanExamples.FlipLoop.Execution
import CertiLean.EndToEnd.Body.Profile
import CertiLean.EndToEnd.Body.Search
import CertiLean.Tactic.Axioms

/-!
# Tests of the self tail calls under the holes of a body witness

`flipLoop b x` calls itself once on `false` when `b` is `true`, and returns `x`. The witness
`cases [leaf, value hole]` of its body passes `BodyModule.checkAt`; its hole is the self tail call
`let _x.4 := flipLoop _x.3 x; return _x.4`, which passes `selfTailCheck`, so
`BodyModule.checkAt_sound_selfTails` certifies the body at `tails = true`, and
`ModuleCallee.ofSelfTail` makes `flipLoop` a declaration of its module. Rejections: a hole that
is not a self tail call (the whole arm of `true`), and the self call with its result not returned.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.EndToEnd.FlipLoop

namespace CertiLeanTest.Body.SelfTails

/-- The self tail call of `flipLoop` passes `selfTailCheck`. -/
example : selfTailCheck directContext tailLet (.return (uniqFVarId 4)) = true := by
  decide +kernel

/-- The self call of `flipLoop` whose result is not returned fails `selfTailCheck`. -/
example : selfTailCheck directContext tailLet (.return (uniqFVarId 2)) = false := by
  decide +kernel

/-- The self tail call of `flipLoop` assigns its parameters in order without overwriting a later
one, so it fails `selfTailBufferedCheck`, the check of the calls through temporaries. -/
example : selfTailBufferedCheck directContext tailLet (.return (uniqFVarId 4)) = false := by
  decide +kernel

/-- The body of `flipLoop` is certified at `tails = true` by one kernel evaluation of
`BodyModule.checkAt` and one of `BodyProfile.checkSelfTails` on the witness
`cases [leaf, value hole]` (`BodyModule.checkAt_sound_selfTails`). -/
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} :
    CalleeBodyReadyWith programCertificate checked runtime projectionIds P primitives functions
      (callee runtime) false [] [] true false
        (LoopParameters.loopCode trueArm) :=
  BodyModule.checkAt_sound_selfTails
    (profile := { literal := some ⟨literalRefinement⟩, boxHeader := some ⟨lp64BoxHeader⟩ })
    (module := {}) (witness := .cases [.leaf, .value .hole]) (by validate_rfl) (by validate_rfl)

/-- `flipLoop` as a declaration of its module from its body certified at `tails = true`
(`ModuleCallee.ofSelfTail`); the closed calls of the module of names other than `flipLoop` refine
by the call knot `closedPrimitives_callsRefine`, in both forms (`CallsRefineWith.both`): no
declaration of the module has their names. -/
noncomputable example {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} :
    ModuleCallee checked runtime projectionIds [declaration]
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [declaration])) functions
      declaration :=
  have selfName : (selfTailFunction runtime).callee.declaration.name = ``flipLoop := name_eq
  ModuleCallee.ofSelfTail (certified := programCertificate)
    (selfTailFunction runtime).toSelfTailCallee checked_input rfl
    (by
      rw [selfName]
      exact (by simp [functions] : functions ``flipLoop = some lowered.function))
    (fun _ member _ => List.mem_singleton.mp member)
    (by
      rw [selfName]
      exact fun _ _ _ _ => Source.Model.Prim.not_of_not_mem (by decide +kernel))
    (CallsRefineWith.both
      (fun _ _ _ _ _ call _ member named => by
        rw [List.mem_singleton.1 member] at named
        exact call.1 named.symm)
      (closedPrimitives_callsRefine.mono fun _ _ _ _ _ call => call.2))
    (BodyModule.checkAt_sound_selfTails
      (profile :=
        { literal := some ⟨prims_withPartialApply_literalRefinement _⟩
          boxHeader := some ⟨lp64BoxHeader⟩ })
      (module := {}) (witness := .cases [.leaf, .value .hole]) (by validate_rfl) (by validate_rfl))

/-- A hole that is not a self tail call, the whole arm of `true`, fails
`BodyProfile.checkSelfTails`. -/
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {projectionIds : ProjectionHeaderClight.Identifiers} :
    BodyProfile.checkSelfTails
      ({ literal := some ⟨literalRefinement⟩, boxHeader := some ⟨lp64BoxHeader⟩ } :
        BodyProfile checked runtime projectionIds Config.lp64Facts.header primitives)
      (callee runtime) (.cases [.leaf, .hole]) (LoopParameters.loopCode trueArm) = false := by
  validate_rfl

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms SelfTailSite.ofCheck BodyModule.checkAt_sound_selfTails
  BodyProfile.checkSelfTails ModuleCallee.ofSelfTail

end CertiLeanTest.Body.SelfTails

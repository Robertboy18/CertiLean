/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.PrimFrame

/-!
# The frame law of the closed calls over the modeled externs

The frame law `CallFrameOut` of the closed calls of the source models, at the arities of the
declarations of the program (`prims.closeCalls P`, which is `prims.closeCallsAt
(GlobalInfo.ofDecls P) P` by definition):

* `closeCalls_frameOut`: for every program, from `prims_closeCallsAt_frameOut`.
* the empty program, ONE EXAMPLE of it.
-/

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime CertiLean.Source.Model

namespace CertiLeanTest.Heap.PrimFrame

/-- The closed calls of every program over the modeled externs, at the arities of its
declarations, have the frame law. -/
theorem closeCalls_frameOut (P : List (Decl .impure)) : CallFrameOut (prims.closeCalls P).call :=
  prims_closeCallsAt_frameOut (CertiLean.GlobalInfo.ofDecls P) P

/-- The closed calls of the empty program have the frame law. -/
example : CallFrameOut (prims.closeCalls []).call := closeCalls_frameOut []

end CertiLeanTest.Heap.PrimFrame

#print axioms CertiLean.Source.Model.prim_frameKeep
#print axioms CertiLean.Source.Model.prims_letFrame
#print axioms CertiLean.Source.Model.prims_referenceEffectFrame
#print axioms CertiLean.Source.Model.prims_closeCallsAt_frameOut
#print axioms CertiLeanTest.Heap.PrimFrame.closeCalls_frameOut

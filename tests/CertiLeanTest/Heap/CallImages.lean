/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Call.Images

/-!
# The images of the closed calls, at one call

* `usize_toNat_images`: the closed call of `USize.toNat` on the word `5`, for every program, every
  arities of the partial applications, heap, frontier and level, is at that level of the closed
  calls (`Source.Model.prims_closeCallsAt_callImages`).
* `usize_toNat_claimImages`: the same call is at every level of the closed calls with the claim
  `True` (`closedCall_callImages` over the modeled externs, whose premises all hold there).
-/

open CertiLean.Runtime

namespace CertiLeanTest.Heap.CallImages

/-- The closed call of `USize.toNat 5` over the modeled externs, for every program, every arities
of the partial applications, heap and frontier. -/
theorem usize_toNat_call (globals : CertiLean.GlobalInfo)
    (P : List (Lean.Compiler.LCNF.Decl .impure)) (heap : Heap) (next : Address) :
    (CertiLean.Source.Model.prims.closeCallsAt globals P).call ``USize.toNat
      [.scalar (.usize 5)] { locals := fun _ => none, heap, next }
      { locals := fun _ => none, heap, next } (.tagged 5) :=
  CertiLean.Source.closedCall_prim
    (CertiLean.Source.Model.Prim.usizeToNat (n := 5)
      (s := { locals := fun _ => none, heap, next }) (by decide))

/-- The closed call of `USize.toNat 5` is at every level of the closed calls, for every program,
every arities of the partial applications, heap, frontier and level. -/
theorem usize_toNat_images (globals : CertiLean.GlobalInfo)
    (P : List (Lean.Compiler.LCNF.Decl .impure)) (heap : Heap) (next : Address) (n : Nat) :
    CallImages (CertiLean.Source.Model.prims.closeCallsAt globals P).call n ``USize.toNat
      [.scalar (.usize 5)] { locals := fun _ => none, heap, next }
      { locals := fun _ => none, heap, next } (.tagged 5) :=
  CertiLean.Source.Model.prims_closeCallsAt_callImages globals P n
    (usize_toNat_call globals P heap next)

/-- The closed call of `USize.toNat 5` is at every level of the closed calls with the claim
`True`, for every program, every arities of the partial applications, heap, frontier and level:
the laws of the modeled externs give the premises of `closedCall_callImages`. -/
theorem usize_toNat_claimImages (globals : CertiLean.GlobalInfo)
    (P : List (Lean.Compiler.LCNF.Decl .impure)) (heap : Heap) (next : Address) (n : Nat) :
    CallImages (fun callee arguments state state' result =>
        CertiLean.Source.closedCall
            (rt := model (CertiLean.Source.Model.prims.withPartialApply globals)) P
            (CertiLean.Source.Model.prims.withPartialApply globals).call
            CertiLean.Source.Model.enter CertiLean.Source.Model.leave callee arguments state
            state' result ∧
          True)
      n ``USize.toNat [.scalar (.usize 5)] { locals := fun _ => none, heap, next }
      { locals := fun _ => none, heap, next } (.tagged 5) :=
  closedCall_callImages (CertiLean.Source.Model.prims_letFrame globals)
    (CertiLean.Source.Model.prims_referenceEffectFrame globals)
    (CertiLean.Source.Model.prims_letHeapRenaming globals)
    (CertiLean.Source.Model.prims_referenceEffectHeapRenaming globals)
    CertiLean.Source.Model.prim_ignoresLocals CertiLean.Source.Model.prim_frameKeep
    CertiLean.Source.Model.Prim.heapRenames (T := fun _ _ _ _ _ => True) 0
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (usize_toNat_call globals P heap next) n

end CertiLeanTest.Heap.CallImages

#print axioms CertiLean.Runtime.CallImages.toBase
#print axioms CertiLean.Runtime.CallImages.succ
#print axioms CertiLean.Runtime.CallImages.le
#print axioms CertiLean.Runtime.CallImages.of_step
#print axioms CertiLean.Runtime.closedCall_callImages
#print axioms CertiLean.Source.Model.prims_closeCallsAt_callImages
#print axioms CertiLeanTest.Heap.CallImages.usize_toNat_call
#print axioms CertiLeanTest.Heap.CallImages.usize_toNat_images
#print axioms CertiLeanTest.Heap.CallImages.usize_toNat_claimImages

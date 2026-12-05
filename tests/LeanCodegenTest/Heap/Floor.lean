/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegenTest.Heap.Run

/-!
# A decrement admitted by the floor an increment raised

`CountedRunReady` reads its floors as `CountsAtLeast`: a local `x` with `0 < floor x` names a
single-threaded object of count at least `floor x`. The `inc` constructor raises the floor of its
local by the increment (`CountsAtLeast.raiseFloor`), and `dec` needs `1 < floor x`.

`incDec_countedRunReady`: in the program and emitter context of `firstExport` (the recorded module
`LeanCodegen.EndToEnd.FirstExport.Source`), the body `inc p n c; dec p; return p` is a counted run
at the floor `ownedFloor` (`p` owns one reference: its object is single-threaded of count at least
1), for every increment `0 < n ≤ LEAN_RC_INC_MAX` and check flag. Without the raise of the floor
by the `inc`, the `dec` of `p` would be rejected at this floor.

No recorded module has this body: Lean 4.35's default pipeline does not emit an increment of a
local followed by a decrement of the same local, and the recorded bodies with reference-count
instructions are `firstExport`, `dropExport` and `keepOpt` (no corpus entry records a body). So
the run is checked on the body alone, without a generated callee whose code it is, and
`lower_countedClightCallRun_heapBoundary` is not applied to it here (it is applied to
`firstExport` in `LeanCodegenTest.Heap.Run`).
-/

namespace LeanCodegenTest.Heap.Floor

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd.FirstExport

/-- The floor of an owned parameter `p`: its object is single-threaded of count at least 1. -/
def ownedFloor (fvarId : FVarId) : Nat :=
  if fvarId.name = (uniqFVarId 1).name then 1 else 0

/-- `p` is returned with the representation of the result of `firstExport`. -/
theorem p_returnReady :
    ReturnTypeReadiness.ReturnReady directContext internalDeclaration.type (uniqFVarId 1) :=
  ⟨_, _, rfl, rfl, rfl⟩

/-- After `inc p n c` with `0 < n`, the floor of `p` is `1 + n`, above 1. -/
theorem raised_shared {count : Nat} (positive : 0 < count) :
    1 < CountsAtLeast.raiseFloor ownedFloor (uniqFVarId 1) count (uniqFVarId 1) := by
  simp only [CountsAtLeast.raiseFloor, ownedFloor, and_self, ↓reduceIte,
    Nat.zero_lt_one]
  omega

/--
`inc p n c; dec p; return p` is a counted run from headroom `headroom + n` to `headroom` at the
floor `ownedFloor`, on every runtime that includes the reference-count layer and every primitive
set with the concrete reference effects, for every increment `0 < n ≤ LEAN_RC_INC_MAX` and check
flag: the increment raises the floor of `p` to `1 + n` and the decrement lowers it to `n`.
-/
theorem incDec_countedRunReady {clightRuntime : Concrete.Runtime.Interface}
    (includes : RefCountRuntimeLayer.Includes clightRuntime)
    (primitives : LeanCodegen.Runtime.Primitives) (headroom count : Nat) (check : Bool)
    (positive : 0 < count) (small : count ≤ 0x10000) :
    CountedRunReady programCertificate checked clightRuntime
      Program.GeneratedMainInlineHeader.identifiers.projection
      primitives.withConcreteReferenceEffects directContext internalDeclaration.type headroom
      (headroom + count) ownedFloor
      (.inc (uniqFVarId 1) count check false
        (.dec (uniqFVarId 1) 1 false false none (.return (uniqFVarId 1)))) := by
  obtain ⟨ownership⟩ := ownershipHeader
  obtain ⟨ids, release, projection_eq⟩ := LeanCodegen.EndToEnd.DropExport.releaseHeader
  exact
    .inc includes ownership small
      (.dec (LeanCodegen.Runtime.withConcreteReferenceEffects_refines primitives) release
        projection_eq.symm (objectLayout_eq release) (raised_shared positive)
        (.return (uniqFVarId 1) p_returnReady (Nat.le_refl _)))

/-- The floor `ownedFloor` alone does not admit the decrement of `p`: `1 < ownedFloor p` fails, so
the `dec` of `p` needs the increment before it. -/
theorem not_shared : ¬ 1 < ownedFloor (uniqFVarId 1) := by
  simp [ownedFloor]

end LeanCodegenTest.Heap.Floor

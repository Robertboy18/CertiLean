/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.RecordingOf
import CertiLean.EndToEnd.Evaluation
import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Heap.CoveredResetScalar

/-!
# Reset blocks in the arms of a byte `cases`

Lean 4.35 compiles a structure update that negates a `Bool` field, as `flip` below
(`{ r with invert := !r.invert }`), to a read of the byte, a `cases` on it, and in each arm a reset
block of the structure: `let invert := sproj[1, 0] r; cases invert | false => (let gate :=
oproj[0] r; jp resetjp _x isShared := ...; ...) | true => (...)`. `checkCoveredJoinsOn` takes a
`cases` on a local of type `UInt8` lowered as an `if` (`caseAlternativesUseSwitch` is `false`)
when every arm passes it; the block is the constructor `CoveredJoinsReadyWith.scalarCases`, whose
simulation is `LocatedRecursiveWith.scalarIfJoins`: the arms keep their join points.

`scalarVerdictWith` (of `CertiLeanTest.Heap.CoveredResetScalar`) is one kernel evaluation of
`checkScalarJoinsWith`, which takes the byte read and then runs `checkCoveredJoinsOn` on the
`cases`. At `resetCalls = true` it takes `flip` with budget 1 (the allocation of the slow arm) and
not with budget 0. certify takes `flip` (before, it rejected it: the arms of the byte `cases`
declare join points). These verdicts are examples; the soundness theorems hold for every
program.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap
open CertiLeanTest.Heap.CoveredResetScalar (scalarVerdictWith)

namespace CertiLeanTest.Heap.ScalarCasesJoins

/-- A reference: a gate and whether it is inverted. -/
structure Ref where
  /-- The gate. -/
  gate : Nat
  /-- Whether the reference is inverted. -/
  invert : Bool

/-- The layouts of `Ref`: one object field and one scalar byte. -/
def refLayouts : List ConstructorLayout := [⟨0, 1, 0, 1⟩]

/-- The reference `r`, with the other polarity. -/
def flip (r : Ref) : Ref := { r with invert := !r.invert }

example : scalarVerdictWith true (recording_of% flip) [some refLayouts] 1 = true := by
  decide +kernel

example : scalarVerdictWith true (recording_of% flip) [some refLayouts] 0 = false := by
  decide +kernel

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean flip

/-- `refines` of `flip` is the claim of the covered route with the scalar join check, at budget 1
and the layouts of `Ref` at `r`. -/
example : CoveredScalarJoinsEntryRefines
    (flip.certified.input.headerProgram flip.certified.inline_closure)
    (flip.certified.input.headerRuntime flip.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [flip.certified.input.declaration]))
    [flip.certified.input.declaration] flip.certified.input.declaration
    flip.certified.input.function 1 flip.certified.layouts :=
  flip.certified.refines

end CertiLeanTest.Heap.ScalarCasesJoins

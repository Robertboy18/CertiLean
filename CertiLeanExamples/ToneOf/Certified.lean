/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Dispatcher
import CertiLeanExamples.ToneOf.Tone
import CertiLean.Tactic.Certify.Certify

/-!
# `certilean toneOf` and the result of the call of `toneOf`

`certilean toneOf` certifies the generated C function of `toneOf` of
`CertiLeanExamples.ToneOf.Source`, an imported module: certify records it from that module's source,
checked against its build (`Tactic.Certify.Imported`), and proves `toneOf.certified.returns`, the
call of the function on the constructor index of every `c : Color` returns `toneOf c`, at every
runtime interface. The checked program and the lowered function of `CertiLeanExamples.ToneOf.Certificate`
are certify's (`checked_eq` uses the assembly certificate), so `returns`, on a constructor
index `v < 3` the call of `toneOfLowered.function` in `clightModel checked runtime` returns
`toneWord v`, is a corollary of `toneOf.certified.returns`.
-/

namespace CertiLean.EndToEnd.ToneOf

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

certilean toneOf

/-- The checked program is the program `certilean toneOf` builds. -/
theorem checked_eq : checked = toneOf.certified.program := by
  apply CheckedProgram.eq_of_input
  exact checked_input.trans ((Program.eq_assembled_of_assemble Config.lp64Facts.helpers_eq
    programCertificate.assemble_eq).trans (by kernel_rfl))

/-- The lowered function of `toneOf` is the function `certilean toneOf` builds. -/
theorem function_eq : toneOfLowered.function = toneOf.certified.function := by kernel_rfl

/-- A constructor index `v < 3` is the index of a `Color` whose `toneOf` is `toneWord v`. -/
private theorem color_of_index {v : UInt8} (index : v.toNat < 3) :
    ∃ c : Color, c.ctorIdx.toUInt8 = v ∧ toneOf c = toneWord v := by
  have cases : v.toNat = 0 ∨ v.toNat = 1 ∨ v.toNat = 2 := by omega
  rcases cases with h | h | h
  · obtain rfl : v = 0 := UInt8.toNat_inj.mp (h.trans (by decide))
    exact ⟨.red, by decide, by decide⟩
  · obtain rfl : v = 1 := UInt8.toNat_inj.mp (h.trans (by decide))
    exact ⟨.green, by decide, by decide⟩
  · obtain rfl : v = 2 := UInt8.toNat_inj.mp (h.trans (by decide))
    exact ⟨.blue, by decide, by decide⟩

/--
**The call of `toneOf`'s generated C function returns `tone`'s word.**

For every runtime interface, constructor index `v < 3` of `Color`, memory and continuation, the
call of `toneOf`'s function `toneOfLowered.function` on the 32-bit integer of `v` in the
concrete Clight model `clightModel checked runtime`, which runs the internal call of `tone`'s
function, returns `toneWord v` (`10`, `20` or `30`).
The returning state carries `continuation.callContinuation`, the given continuation without its
sequence, loop and switch frames.
-/
theorem returns
    (runtime : Concrete.Runtime.Interface)
    {v : UInt8} (index : v.toNat < 3)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime)) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked runtime)
        (Clight1FunctionEntry checked runtime)
        (.calling (.internal toneOfLowered.function) [.int v.toUInt32] continuation
          initialMemory)
        traces (.returning (.int (toneWord v)) continuation.callContinuation finalMemory) := by
  obtain ⟨c, rfl, word⟩ := color_of_index index
  rw [← word]
  have run := toneOf.certified.returns c
  rw [← checked_eq, ← function_eq] at run
  exact run runtime initialMemory continuation

/-- `returns` for the fixed runtime `dispatcher checked`, the data runtime layers over the empty
interface (`EndToEnd.dispatcher`). -/
theorem returns_dispatcher
    {v : UInt8} (index : v.toNat < 3)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal toneOfLowered.function) [.int v.toUInt32] continuation
          initialMemory)
        traces (.returning (.int (toneWord v)) continuation.callContinuation finalMemory) :=
  returns (dispatcher checked) index initialMemory continuation

end CertiLean.EndToEnd.ToneOf

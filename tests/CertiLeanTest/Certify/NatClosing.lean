/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Evaluation
import CertiLean.Tactic.Certify.NatClosing
import CertiLean.Tactic.Certify.Record
import CertiLean.Tactic.Kernel

/-!
# The definitions of a recorded program at the C names of the exported `Nat` runtime functions

`shlOf x y = x <<< y`, whose C body calls the exported runtime function `lean_nat_shiftl`.
`EndToEnd.natModuleCallRefines` takes the premise `NatExternal.Externals program`: at the C name
of every operation of the table of the exported `Nat` runtime functions, the program defines no
function or the external of the operation's contract (`NatExternal.callee`). `externals` is that
premise at the checked program of the recording of `shlOf` under `Config.lp64`, which declares
`lean_nat_shiftl` as `NatExternal.callee .shiftLeft` and defines nothing at `lean_nat_pow`,
`lean_nat_gcd` and `lean_nat_log2`: one kernel evaluation per operation.
-/

open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EndToEnd CertiLean.Tactic.Header

namespace CertiLeanTest.Certify.NatClosing

/-- The left shift of two naturals, which Lean's compiler compiles to a call of
`Nat.shiftLeft`. -/
def shlOf (x y : Nat) : Nat := x <<< y

certilean_record shlOf

noncomputable section

kernel_eval evaluation : Evaluation := evaluate Config.lp64 shlOf.certified.record

/-- The facts of every stage of `evaluation`. -/
theorem valid : evaluation.Valid Config.lp64 shlOf.certified.record :=
  evaluate_valid evaluation_eq

/-- The typed initialization sections built for the recording. -/
kernel_eval sections : Clight.GeneratedSections :=
  Clight.build shlOf.certified.record.moduleName shlOf.certified.record.emitEnvironment
    shlOf.certified.record.localDeclarations

/-- The checks of `evaluation` that `evaluate` does not compute: the rendering of its typed
sections, and the freshness of its lowered names for the LP64 prelude. -/
theorem checks : evaluation.Checks Config.lp64Facts shlOf.certified.record where
  render_eq := valid.render_eq_of_build sections_eq <| by
    simp only [sections, Clight.GeneratedSections.render,
      InitializationClight.Program.render, InitializationClight.Section.render,
      InitializationClight.importedDeclarationText,
      InitializationClight.renderStatements, InitializationClight.Statement.render,
      Surface.Expr.render, Surface.IntegerSuffix.render, List.map_cons, List.map_nil]
    decide +kernel
  own := by decide +kernel
  disjoint := by decide +kernel

/-- The checked program of the recording defines `lean_nat_shiftl` as the external of the
contract of `Nat.shiftLeft` (`NatExternal.callee .shiftLeft`), and no function at the C names of
the other operations of the table. -/
theorem externals : NatExternal.Externals (valid.program Config.lp64Facts checks) := by
  intro op
  cases op
  · exact Or.inr (by kernel_rfl)
  all_goals exact Or.inl (by kernel_rfl)

end

end CertiLeanTest.Certify.NatClosing

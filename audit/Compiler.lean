module

import all Lean.Compiler.IR.Basic
import all CertiLean.Tactic.Certify.Certify

/-!
# Lean's classifier, from source to its compiled C model

Run `lake env lean audit/Compiler.lean`. The generated theorem supplies the
layout of the actual compiled call. The tag is independent of its payload.
-/

certilean Lean.IR.Decl.isExtern

namespace CertiLean.Toolchain

/-- On all declarations, the IR classifier accepts exactly external declarations. -/
theorem isExtern_iff (d : Lean.IR.Decl) :
    d.isExtern = true ↔ ∃ f xs t attr, d = .extern f xs t attr := by
  cases d <;> simp [Lean.IR.Decl.isExtern]

open CertiLean.EmitC CertiLean.EndToEnd CertiLean.Source.Claim
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Transport the classifier specification to every represented call, including
the termination guarantee. The result is the C byte 1 exactly for externs. -/
theorem compiledClassifier :
    let p := Lean.IR.Decl.isExtern.certified.input.program
    let fn := Lean.IR.Decl.isExtern.certified.input.function
    let layout := ((TagTest.caller? Lean.IR.Decl.isExtern.certified.function).get
      (by decide +kernel)).layout
    let shape : Lean.IR.Decl → ObjectIndexTarget.Discriminant :=
      fun d => d.casesOn (fun _ _ _ _ _ => ⟨0, by decide⟩) (fun _ _ _ _ => ⟨1, by decide⟩)
    let system := clightSystem p (dispatcher p) fn
    let inputs := (ObjectIndexTarget.inputs p layout shape).atCalls fun _ _ h => h
    Terminates system inputs ∧
      ∀ d x, inputs.Rep d x → ∀ y, system.Run x y →
        (y = .int 1 ↔ ∃ f xs t attr, d = .extern f xs t attr) := by
  have checked := Lean.IR.Decl.isExtern.certified.total
  refine ⟨checked.2, ?_⟩
  intro d x hx y run
  have result : y = .int d.isExtern.toUInt8.toUInt32 := checked.1 d x hx y run
  rw [result, ← isExtern_iff]
  cases d.isExtern <;> decide

#assert_axioms compiledClassifier isExtern_iff

end CertiLean.Toolchain

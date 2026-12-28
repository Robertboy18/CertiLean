/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLean.Tactic.Certify.CheckedTable.File

/-! # The ordinary checked table retains its full statement. -/

namespace CertiLeanTest.Certify.CheckedBodies

open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.CheckedTable
open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation

open CertiLean.EndToEnd

/-- Factoring the profiles must preserve the complete ordinary member
and body checks definitionally for every file, table and runtime. -/
example {input : Closing.Input} {Op : Type} {runtime : Runtime.Interface} {ghost : MpzGhost}
    (file : File input) (T : Source.Model.CallTable Op) (bindings : Bindings Op)
    (value : Name → SourceValue) (apply : Application) (inline : input.inlineClosure = true)
    (layers : RouteLayers input.program runtime ghost true) :
    file.Bodies T bindings value apply inline layers =
  (∀ member ∈ file.members,
    ∃ callee : JoinedCallee input.program runtime,
      callee.declaration = member.declaration ∧
      callee.baseContext = input.resolved.context input.runtime ∧
      file.functions member.declaration.name = some callee.lowered.function ∧
      callee.directContext = member.directContext ∧
      ∃ witness : Witness Op,
        witness.check bindings T (file.profile T value apply inline layers)
          (file.standardProfile inline layers) file.module file.declarations callee true (joinsOf member.declaration)
          file.need.drops file.need.tags file.need.scalars file.need.closures
          file.excluded file.checked callee.code = true) := rfl

end CertiLeanTest.Certify.CheckedBodies

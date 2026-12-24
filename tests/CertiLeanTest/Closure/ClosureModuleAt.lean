/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Closure.ModuleAt

/-!
# The primitive calls of a module claim back to the closure blocks

`Closing.moduleEntryClosureCountedRefinesAt_closures` (`EndToEnd/Closing/Closure/ModuleAt.lean`)
proves the runs of the primitive calls at the names of the function map by
`Closing.callsRefineAt_closureLinks`. The example: without links, for every module whose members
name no modeled extern, at every code map, closure applications and arities. The code map of the
premise `entry` is the one of `CertiLeanTest.Closure.BodyReadyTo`.
-/

namespace CertiLeanTest.Closure.ClosureModuleAt

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- Without links, the primitive calls of a module whose members name no modeled extern are runs
at the counts at headroom 0 and the closure heap relation at every code map. -/
example {input : Closing.Input} {members : List Closing.Input} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {globals : GlobalInfo}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (code : Name → Value) :
    CallsRefineAt
      (WithCounts 0 fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      program runtime projectionIds (members.map Closing.Input.declaration)
      (Closing.moduleLinkedFunctions members [])
      ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call :=
  Closing.callsRefineAt_closureLinks (globals := globals) checkedProgramInput [] (by simp)
    notExtern
    (fun _ declarationMem => by
      obtain ⟨member, memberMem, rfl⟩ := List.mem_map.mp declarationMem
      exact notExtern member memberMem)
    code

end CertiLeanTest.Closure.ClosureModuleAt

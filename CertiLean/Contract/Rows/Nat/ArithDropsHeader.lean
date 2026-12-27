/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Nat.ArithClosing
public import CertiLean.Contract.Rows.Nat.ArithDropsModule
public import CertiLean.Simulation.Concrete.Body.RunValidate

/-!
# The contract module route with checked drops and the Nat arithmetic at the inline-closure header

The route of `CertiLean.Contract.Rows.Nat.ArithDropsModule` at the inline-closure header: the
base runtime is `NatArithRun.extend` of the data runtime layers over `dispatcherBase` at the
generated-main projection identifiers, the runtime of the header claims of the Nat arithmetic
(`EndToEnd.headerNatArithRuntime`), at the headed ghost of `MpzGhost.withMalloc`.

* `BodyProfile.headerNatArithDrops`: the profile `BodyProfile.headerDropsOver` at that runtime,
  `BodyProfile.headerContractOver` with the header certificate of `lean_dec`, `lean_dec_ref` and
  `lean_dec_ref_known`, which the inline-closure header declares as externals
  (`EndToEnd.inlineDecrementHeader`): a body that decrements an object at `drops` calls the
  external `lean_dec` there. `BodyProfile.headerDrops` is the same profile at the data runtime
  layers without the Nat arithmetic, the profile of `EndToEnd.HeaderCountedDropsModuleCallRefines`.
* `EndToEnd.HeaderCountedDropsNatArithModuleCallRefines`: the claim,
  `CountedDropsContractModuleCallRefinesOver` at that base runtime and those identifiers.

`Closing.Input.CalleeEntryReady.countedDropsNatArithModuleCallRefinesOver_linked` states the claim
(compiler IR → C refinement under the contract scope) at that base runtime, whose `lean_is_scalar` layer is
`EndToEnd.headerNatArith_isScalar`, at the names `bigResultNames` of the module
(`bigResultMembers_sound`, `bigResultNames_members`), for every module and every program.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.EmitC
open CertiLean.Tactic.Header

/-- The profile `BodyProfile.headerContractOver input inline globals data` at a runtime `runtime`
that includes the data layers at the generated-main projection identifiers (`data`), with the
header certificate of the external `lean_dec`, `lean_dec_ref` and `lean_dec_ref_known` of the
inline-closure header (`EndToEnd.inlineDecrementHeader`): a body that decrements an object at
`drops` calls the external `lean_dec` there. -/
noncomputable def BodyProfile.headerDropsOver (input : EndToEnd.Closing.Input)
    (inline : input.inlineClosure = true) (globals : GlobalInfo) {runtime : Runtime.Interface}
    (data : DataRuntimeIncludes runtime input.program
      Program.GeneratedMainInlineHeader.identifiers.projection) :
    BodyProfile input.program runtime Program.GeneratedMainInlineHeader.identifiers.projection
      input.header (Source.Model.prims.withPartialApply globals) :=
  { BodyProfile.headerContractOver input inline globals data with
    decrementHeader := some ⟨EndToEnd.inlineDecrementHeader (input.inlineHeader_build_eq inline)⟩ }

/-- `BodyProfile.headerDropsOver` at the runtime
`ContractLayer.extend (NatArithRun.extend (DataRuntime dispatcherBase input.program ids) ghost)
ghost` of a ghost `ghost`, with the generated-main projection identifiers `ids`: the profile of the
members of `EndToEnd.HeaderCountedDropsNatArithModuleCallRefines`, whose bodies decrement
objects. -/
noncomputable def BodyProfile.headerNatArithDrops (input : EndToEnd.Closing.Input)
    (inline : input.inlineClosure = true) (globals : GlobalInfo) (ghost : MpzGhost) :
    BodyProfile input.program
      (ContractLayer.extend
        (NatArithRun.extend
          (DataRuntime EndToEnd.dispatcherBase input.program
            Program.GeneratedMainInlineHeader.identifiers.projection) ghost) ghost)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.headerDropsOver input inline globals
    (((DataRuntimeIncludes.dataRuntime _ _ _).lift _).lift _)

/-- `BodyProfile.headerDropsOver` at the runtime
`ContractLayer.extend (DataRuntime dispatcherBase input.program ids) ghost` of a ghost `ghost`,
with the generated-main projection identifiers `ids`: the profile of the members of
`EndToEnd.HeaderCountedDropsModuleCallRefines`, whose bodies decrement objects. -/
noncomputable def BodyProfile.headerDrops (input : EndToEnd.Closing.Input)
    (inline : input.inlineClosure = true) (globals : GlobalInfo) (ghost : MpzGhost) :
    BodyProfile input.program
      (ContractLayer.extend
        (DataRuntime EndToEnd.dispatcherBase input.program
          Program.GeneratedMainInlineHeader.identifiers.projection) ghost)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.headerDropsOver input inline globals ((DataRuntimeIncludes.dataRuntime _ _ _).lift _)

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header

/-- `CountedDropsContractModuleCallRefinesOver` at the Nat arithmetic over the data runtime
layers of `dispatcherBase` at the generated-main projection identifiers and the ghost
`MpzGhost.withMalloc`: the claim of a module with checked drops and the Nat arithmetic at the
inline-closure header. -/
def HeaderCountedDropsNatArithModuleCallRefines (program : CheckedProgram)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  CountedDropsContractModuleCallRefinesOver
    (NatArithRun.extend
      (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection))
    MpzGhost.withMalloc program Program.GeneratedMainInlineHeader.identifiers.projection P function
    declaration code

end CertiLean.EndToEnd

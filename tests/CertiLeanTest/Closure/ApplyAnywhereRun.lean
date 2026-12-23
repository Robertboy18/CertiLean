/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Closure.BodyReadyTo
import CertiLeanTest.Header.ApplyThen

/-!
# The claim of the module route with closure applications, with every premise discharged

`pairThenApply f a` (`CertiLeanTest.Header.ApplyCallees`) calls the generated `natPair` and then
applies its closure parameter `f`: `certilean` certifies it by the module route with closure
applications (`Counted.certifyApplied`), whose claim holds for every call relation `call` and code
map under `CalleesRun` and three more premises. This module discharges them together at the calls of
`natId` and gives a source run of the body:

* `applyTable`, `applyCode`: the program holds `lean_inc` and `natIdFunction`, and the code map that
  sends every function with a partial application source function to the block of its C function;
* `pairThenApply_refines`: the claim `pairThenApply.certified.refines` at `natIdCall` and that code
  map, with no premise but the block of `natIdFunction`, which exists (`applyTable.symbol`);
* `pairThenApply_run`: a run of the body from the state of `natIdClosure`, on the closure and the
  tagged `5`: the claim is about a run that exists.

The results are about one generated program and one run: one example.
-/

namespace CertiLeanTest.Closure.ApplyAnywhereRun

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd
open CertiLean.EmitC
open CertiLeanTest.Header.ApplyCallees
open CertiLeanTest.Header.ApplyThen (natIdClosure natIdApplication pairPrimitives)

/-- The generated program of `pairThenApply`. -/
noncomputable abbrev applyProgram : CheckedProgram := pairThenApply.certified.input.program

/-- The runtime of the claim of `pairThenApply`: the closure applications over the dispatcher. -/
noncomputable abbrev applyRuntime : Concrete.Runtime.Interface :=
  ClosureApplicationRuntimeLayer.extend applyProgram (dispatcher applyProgram)

set_option maxRecDepth 65536 in
/-- The generated program of `pairThenApply` satisfies `NatIdTable`. -/
theorem applyTable : NatIdTable applyProgram :=
  ⟨pairThenApply.certified.input.programCertificate.definitionNamesNodup,
    header_member% pairThenApply "lean_inc" leanIncDefinition,
    lowered_member% natId in pairThenApply⟩

set_option maxRecDepth 65536 in
/-- In the emitter context of `pairThenApply`, every partial application source function of `natId`
has the identifier `natIdIdentifier`. -/
theorem natId_identifier {info : Direct.FunctionInfo}
    (source :
      CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
        pairThenApply.certified.input.directContext LP64ClightContext.context ``natId info) :
    source.identifier = natIdIdentifier :=
  BodyReadyTo.identifier_of_resolved (by decide +kernel) source

/-- The code map `BodyReadyTo.sourceCode` of the emitter context of `pairThenApply`. -/
noncomputable abbrev applyCode (fallback : Value) : Name → Value :=
  BodyReadyTo.sourceCode pairThenApply.certified.input.directContext
    (clightModel applyProgram applyRuntime).findSymbol fallback

/-- The members of the module of `pairThenApply`: its declaration, `natPair` and `natId`. -/
noncomputable abbrev applyMembers : List (Decl .impure) :=
  List.map Closing.Input.declaration
    [pairThenApply.certified.input,
      pairThenApply.certified.callee.CertiLeanTest.Header.ApplyCallees.natPair.input,
      pairThenApply.certified.callee.CertiLeanTest.Header.ApplyCallees.natId.input]

/-- **The claim of the module route with closure applications, every premise discharged.** At the
calls `natIdCall` and the code map `applyCode`: `CalleesRun` by `NatIdTable.calleesRun`, the calls
keep the state and return objects, and the code map by `BodyReadyTo.sourceCode_pointers`. -/
theorem pairThenApply_refines {block : Block}
    (symbol :
      (clightModel applyProgram (dispatcher applyProgram)).findSymbol natIdIdentifier =
        some block) :
    ModuleEntryClosureCountedReachedRefines applyProgram applyRuntime dispatcherIds
      (CertiLean.GlobalInfo.ofDecls applyMembers) applyMembers pairThenApply.certified.function
      pairThenApply.certified.input.declaration pairThenApply.certified.code
      (applyCode (.pointer block Offset.zero)) (MatchedApplyClosure natIdCall) :=
  pairThenApply.certified.refines natIdCall (applyCode (.pointer block Offset.zero))
    (applyTable.calleesRun dispatcherIds symbol
      (BodyReadyTo.sourceCode_of_identifier natId_identifier symbol))
    (by rintro _ _ _ _ _ ⟨-, rfl, -⟩ _; rfl)
    (by rintro _ _ _ _ _ ⟨-, -, _, -, -, rfl⟩; trivial)
    -- Entering the declaration preserves the module's function lookup and C identifier.
    (fun source => BodyReadyTo.sourceCode_pointers
      (source.transport (c' := pairThenApply.certified.input.directContext) (by rfl)))

/-- The model of the claim `pairThenApply_refines`. -/
noncomputable abbrev applyModel : CertiLean.RuntimeModel :=
  CertiLean.Runtime.model
    (pairPrimitives.closeCallsAt (CertiLean.GlobalInfo.ofDecls applyMembers) applyMembers)

set_option maxRecDepth 65536 in
/-- **A terminating source run of the claim.** Entered with the closure of `natIdClosure` and the
tagged `5`, the body of `pairThenApply` returns the pair at address 2: an increment of the tagged
argument, the closed call of `natPair`, whose body calls `natId` and allocates the pair at address
1, the application of the closure (`natIdApplication`) and the outer pair. -/
theorem pairThenApply_run :
    ∃ entryState bodyState,
      CertiLean.bindParams applyModel pairThenApply.certified.input.declaration.params.toList
          [natIdClosure.2, .tagged 5] (CertiLean.Source.Model.enter natIdClosure.1) =
        some entryState ∧
      CertiLean.Exec applyModel .empty entryState pairThenApply.certified.input.code
        (.returned (.heap 2) bodyState) :=
  ⟨_, _, rfl,
    .increment rfl (CertiLean.Runtime.Increment.taggedChecked _ _ _)
      (.letStep (.fullApply (.cons (.fvar rfl) .nil)
        (CertiLean.Source.closedCall_body
          (rt := CertiLean.Runtime.model
            (pairPrimitives.withPartialApply (CertiLean.GlobalInfo.ofDecls applyMembers)))
          (prim := pairPrimitives.call) (enter := CertiLean.Source.Model.enter)
          (leave := CertiLean.Source.Model.leave) (P := applyMembers)
          (d := pairThenApply.certified.callee.CertiLeanTest.Header.ApplyCallees.natPair.input
            |>.declaration)
          (.tail _ (.head _)) rfl rfl
          (.letStep (.fullApply (.cons (.fvar rfl) .nil)
            (CertiLean.Source.closedCall_body
              (rt := CertiLean.Runtime.model
                (pairPrimitives.withPartialApply (CertiLean.GlobalInfo.ofDecls applyMembers)))
              (prim := pairPrimitives.call) (enter := CertiLean.Source.Model.enter)
              (leave := CertiLean.Source.Model.leave) (P := applyMembers)
              (d := pairThenApply.certified.callee.CertiLeanTest.Header.ApplyCallees.natId.input
                |>.declaration)
              (.tail _ (.tail _ (.head _))) rfl rfl
              (.increment rfl (CertiLean.Runtime.Increment.taggedChecked _ _ _) (.return rfl))))
            (.letStep (.constructor (.cons (.fvar rfl) (.cons (.fvar rfl) .nil)) rfl)
              (.return rfl)))))
        (.letStep (.closureApply rfl (.cons (.fvar rfl) .nil) (natIdApplication _ rfl))
          (.letStep (.constructor (.cons (.fvar rfl) (.cons (.fvar rfl) .nil)) rfl)
            (.return rfl))))⟩

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms pairThenApply_refines pairThenApply_run

end CertiLeanTest.Closure.ApplyAnywhereRun

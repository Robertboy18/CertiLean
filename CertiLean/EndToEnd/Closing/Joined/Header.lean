/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Body.Profile
public import CertiLean.EndToEnd.Closing.Closure.Header
public import CertiLean.EndToEnd.Closing.Joined.Calls

/-!
# Bodies with join points, calls and projections at the inline-closure header

The projection and unbox `let`s of the join route with call `let`s (`JoinDataStep`) need the
projection identifiers of the generated-main inline header, which the profile `BodyProfile.header`
of an input evaluated with the inline-closure header has.

* `Closing.Input.CalleeEntryReady.joinDataRefine_header`: for such an input whose
  `CalleeEntryReady` holds, the Clight function `input.function` refines the body with the calls of
  the declaration closed (`ModuleCallRefinesAt`) in `input.headerProgram inline` at the runtime
  `input.headerRuntime inline`, when the body has the facts `JoinStepsBody` with the `let`s of
  `joinStepCheck` at `BodyProfile.header` and a call table over `input.linkedFunctions links`:
  `CalleeEntryReady.joinDataRefine_profile` at that profile, whose runtime has the data layers
  (`DataRuntimeIncludes.dataRuntime`) and whose header certificates are all present.

Compiler IR → C refinement, for every such input, list of links and call table.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace Closing

namespace Input

variable {input : Input}

/--
**A body with join points, calls and projections refines under its closed calls at the
inline-closure header (compiler IR → C refinement).** For an input evaluated with the inline-closure header
(`inline`) whose `CalleeEntryReady` holds, a list `links` of extern names with Clight functions
(`Header.ExternLink`) and a call table `module` over `input.linkedFunctions links` in
`input.headerProgram inline`, if the body has the facts `JoinStepsBody` with the `let`s of
`joinStepCheck` (call `let`s and projection and unbox `let`s) at the profile `BodyProfile.header`
of the build of that header and the arities `lineArity input.directContext`, the Clight function
`input.function` refines the body with the calls of the declaration closed
(`ModuleCallRefinesAt`) in `input.headerProgram inline` at the runtime `input.headerRuntime inline`
and the generated-main projection identifiers: `CalleeEntryReady.joinDataRefine_profile` at that
profile. For every such input, list of links and call table.
-/
theorem CalleeEntryReady.joinDataRefine_header (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (module : BodyModule (input.headerProgram inline) (input.linkedFunctions links))
    (body :
      input.JoinStepsBody
        (joinStepCheck
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls [input.declaration]))
          module [input.declaration] input.directContext input.function)
        (lineArity input.directContext)) :
    ModuleCallRefinesAt (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection [input.declaration] input.function
      input.declaration input.code :=
  haveI := input.sameInput_headerProgram inline
  ready.joinDataRefine_profile linked (DataRuntimeIncludes.dataRuntime _ _ _) _ module body rfl rfl

end Input

end Closing

end CertiLean.EndToEnd

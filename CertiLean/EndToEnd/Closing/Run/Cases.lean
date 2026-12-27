/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Shaped
public import CertiLean.Simulation.Concrete.Body.RunCases

/-!
# The run route after object `cases`, at the header program of an input

* `Input.headerObjectTagLayer`: the object-tag layer of the header program and runtime of an input
  evaluated with the inline-closure header.
* `Input.checkRunCases_taggedArgumentsCountedRefines`: a body of a generated callee over them that
  passes `BodyProfile.checkRunCases` under `BodyProfile.header` on its parameters has
  `TaggedArgumentsCountedRefines` (compiler IR → C refinement, every input).
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

namespace Closing

namespace Input

/-- The object-tag layer of the header program and runtime of an input evaluated with the
inline-closure header (`inline`): `ObjectTagLayer.header` at the `lean_is_scalar` layer of its data
runtime. -/
noncomputable def headerObjectTagLayer (input : Input) (inline : input.inlineClosure = true) :
    ObjectTagLayer (input.headerProgram inline) (input.headerRuntime inline) :=
  ObjectTagLayer.header input.programCertificate [] (input.inlineHeader_build_eq inline)
    (DataRuntimeIncludes.dataRuntime _ _ _).isScalar

/--
**A body after object `cases` at the header program of an input (compiler IR → C refinement).** For an input
evaluated with the inline-closure header (`inline`), every generated callee over its header program
and runtime with the base context of the input, and every body that passes
`BodyProfile.checkRunCases` under the profile `profile` at the run call targets `runCalls`, with no
statics and no once cells, on all its parameters owned (`checked`), has
`TaggedArgumentsCountedRefines` from `headroom` to `finalHeadroom`, when the parameters have
distinct names and no identifier of a definition of the program is a local of the function:
`BodyProfile.checkRunCases_taggedArgumentsCountedRefines` at `headerObjectTagLayer`.
-/
theorem checkRunCases_taggedArgumentsCountedRefines (input : Input)
    (inline : input.inlineClosure = true)
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    {primitives : CertiLean.Runtime.Primitives}
    {profile :
      BodyProfile (input.headerProgram inline) (input.headerRuntime inline)
        Program.GeneratedMainInlineHeader.identifiers.projection input.header primitives}
    {release :
      Option (PLift (ReleaseFacts (input.headerProgram inline)
        Program.GeneratedMainInlineHeader.identifiers.projection input.header))}
    {decHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              input.header)))}
    {runCalls :
      List (RunCallTarget (input.headerProgram inline) (input.headerRuntime inline)
        Program.GeneratedMainInlineHeader.identifiers.projection primitives)}
    {strict : Bool} {finalHeadroom headroom : Nat} {witness : BodyWitness}
    (checked :
      profile.checkRunCases release decHeader callee [] [] runCalls strict finalHeadroom headroom
        (callee.declaration.params.toList.map Param.fvarId) [] witness callee.code = true)
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (globals : globalsAbsent (input.headerProgram inline) callee.lowered.function = true) :
    TaggedArgumentsCountedRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection primitives callee.lowered.function
      callee.declaration callee.code headroom finalHeadroom :=
  BodyProfile.checkRunCases_taggedArgumentsCountedRefines (certified := input.programCertificate)
    (input.headerObjectTagLayer inline) checked rfl baseContext_eq nodup globals

end Input

end Closing

end CertiLean.EndToEnd

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.Module
public import CertiLean.EndToEnd.Closing.Shaped

/-!
# The module claim of a body that applies closures, at the inline-closure header

A body that applies a closure parameter and projects a field of an object (`let y := x.i`) or
unboxes a scalar runs, on the line route, in a program whose header defines the projection and
unboxing helpers: an input evaluated with the inline-closure header (`input.inlineClosure = true`),
over the checked program `input.headerProgram inline` and the data runtime layers
`input.headerRuntime inline` at the generated-main projection identifiers, extended by the rule of
`lean_apply_n` (`ClosureApplicationRuntimeLayer.extend`):

* `inlineApplicationHeader`: the inline-closure header declares `lean_apply_n` for every fixed
  arity `n` (no name `lean_apply_n` is one that the header defines);
* `Closing.Input.sameInput_headerProgram`: the program `input.headerProgram inline` has the input
  of `input.program` (`SameInput`), so `Closing.Input.CalleeEntryReady.entryClosurePapRefines` and
  `Closing.Input.LineCalleeReady.entryClosureCountedRefines` hold at that program, runtime and
  projection identifiers, for every module of members of the line route.

The results hold for every input of the line route evaluated with that header. Compiler IR → C refinement.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- A successful build of the inline-closure header `header` declares the external
`lean_apply_n` of every fixed arity `n`, as `lp64ApplicationHeader` for the LP64 header: no name
`lean_apply_n` with `n ≤ closureMaxArgs` is one that the header defines
(`InlineRuntimeHeaderClight.isTransparentName`, decided by the kernel for the sixteen arities). -/
theorem inlineApplicationHeader {imports : List String} {header : Program.HeaderBoundary}
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports =
        .ok header)
    (arity : ClosureApplicationHeaderClight.FixedArity) :
    Nonempty
      (ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
        header arity) :=
  have external :
      ∀ value, value ≤ RuntimeHeaderClight.closureMaxArgs →
        GeneratedMain.InlineRuntimeHeaderClight.isTransparentName
          ("lean_apply_" ++ toString value) = false := by
    decide
  GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _ _
    (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs
      (ClosureApplicationHeaderClight.fixedSpec_mem_externalSpecs _ arity)
      (external arity.value arity.bounded))
    headerBuilt

namespace Closing

/-- The checked program of an input evaluated with the inline-closure header has the input of its
checked program (`SameInput`), for the generated callees of its entry facts there. -/
instance Input.sameInput_headerProgram (input : Input) (inline : input.inlineClosure = true) :
    SameInput (input.headerProgram inline) input.program :=
  ⟨rfl⟩

end Closing

end CertiLean.EndToEnd

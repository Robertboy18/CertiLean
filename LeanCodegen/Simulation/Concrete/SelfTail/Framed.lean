/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.SelfTail.Closed

/-!
# The framed closed self tail recursion of a generated function

A self tail recursive declaration called from another declaration of its module is a
`ModuleCallee`: its body needs a framed located simulation (`FramedLocatedRecursive`), whose
return states preserve the blocks the caller reserves. This module gives the framed body and the
module callee of a self tail recursive declaration, in any module in which the declaration is the
only one with its name:

* The framed restart of a self tail call is `SelfTailRestart` at the root frame
  `⟨reserved, rootMemory, returnType⟩`, and its framed located step is
  `LocatedRecursiveWith.selfTailLet` (`SelfTail/Let.lean`) at that frame.
* `SelfTailFunction.FramedBody` is the framed located body under framed restarts, over any
  primitives: `BodyAt` (`SelfTail/Closed.lean`) at every root frame with the declaration's result
  type.
* `SelfTailFunction.moduleCallee`: the declaration as a `ModuleCallee` of its module. The
  frame-generic `SelfTailFunction.restart` and `SelfTailFunction.startRuns` of
  `SelfTail/Closed.lean`, at the root frame of the call, prove its framed restarts and that every
  closed call of the module runs from `_start`.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

namespace SelfTailFunction

variable {program : CheckedProgram} {runtime : Runtime.Interface}

/--
The framed located body of `f` over the primitives `primitives`: the body at every root frame
`⟨reserved, rootMemory, f.callee.declaration.type⟩` (`BodyAt`). For every call relation `calls`,
if every self tail call restarts at `_start` (`SelfTailRestart` at that frame, under every Clight
tail), the body is a framed located recursive simulation over the primitives whose calls are
`calls`, at every root, in every continuation, with the returned values at the declaration's
result type.
-/
abbrev FramedBody (f : SelfTailFunction program runtime)
    (primitives : LeanCodegen.Runtime.Primitives) : Prop :=
  ∀ {reserved : Block → Prop} {rootMemory : Memory.State},
    f.BodyAt (some ⟨reserved, rootMemory, f.callee.declaration.type⟩) primitives

/--
**A self tail recursive declaration as a declaration of its module.** In a module `P` in which
`f`'s declaration is the only declaration with its name, over primitives that make no call of
that name, with a map `functions` that sends the name to `f`'s lowered function, the framed body
of `f` makes it a `ModuleCallee`: a call relation contained in the closed calls of `P` has its
calls in `f.StartRuns` at the root frame of the call (`startRuns`), which give the framed
restarts of the body (`restart`).
-/
def moduleCallee (f : SelfTailFunction program runtime)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : LeanCodegen.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (framedBody : f.FramedBody primitives)
    (primitiveCalls :
      ∀ arguments state finalState result,
        ¬ primitives.call f.callee.declaration.name arguments state finalState result)
    (unique : ∀ d ∈ P, d.name = f.callee.declaration.name → d = f.callee.declaration)
    (mapped : functions f.callee.declaration.name = some f.callee.lowered.function) :
    ModuleCallee program runtime projectionIds P primitives functions f.callee.declaration where
  callee := f.callee
  declaration_eq := rfl
  functionLookup := mapped
  recursive _ closed _ _ _ _ _ _ _ :=
    framedBody fun argumentArray resultId clightTail =>
      f.restart
        (fun _ _ _ _ _ call => f.startRuns framedBody primitiveCalls unique (closed _ _ _ _ _ call))
        argumentArray resultId clightTail

end SelfTailFunction

end LeanCodegen.CompCert.V318.Concrete.Runtime

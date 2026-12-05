/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EmitC.Ready.Objects
import LeanCodegen.Passes.ElimDead.Trace

/-!
# Object readiness after dead-local elimination

Lean's dead-local pass removes unused lets, joins, and field updates while
retaining every surviving declaration unchanged. This module proves that an
exact trace of the pass (`DeadCodeTrace`, `DeadAltTrace`, `DeadAltsTrace`)
preserves the object-representation readiness certificate
(`ObjectRepresentationReadiness.CodeReady`) that generated-C simulation consumes.
-/

namespace LeanCodegen.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen
open LeanCodegen.EmitC
open ObjectRepresentationReadiness

mutual

  /--
  Dead-local elimination cannot introduce an object-sensitive operation that
  was absent from the source code.
  -/
  theorem DeadCodeTrace.preserveObjectReadiness
      (trace : DeadCodeTrace start source finish target)
      (ready :
        ObjectRepresentationReadiness.CodeReady context source) :
      ObjectRepresentationReadiness.CodeReady context target :=
    match trace, ready with
    | .keepLet hnext _, .letDecl hvalue hsourceNext =>
        .letDecl hvalue
          (DeadCodeTrace.preserveObjectReadiness
            hnext hsourceNext)
    | .eraseLet hnext _ _, .letDecl _ hsourceNext =>
        DeadCodeTrace.preserveObjectReadiness
          hnext hsourceNext
    | .keepJoin hnext _ hbody,
        .joinPoint hsourceBody hsourceNext =>
        .joinPoint
          (DeadCodeTrace.preserveObjectReadiness
            hbody hsourceBody)
          (DeadCodeTrace.preserveObjectReadiness
            hnext hsourceNext)
    | .eraseJoin hnext _, .joinPoint _ hsourceNext =>
        DeadCodeTrace.preserveObjectReadiness
          hnext hsourceNext
    | .jump, .jump =>
        .jump
    | .cases halternatives, .cases hsourceAlternatives =>
        .cases
          (DeadAltsTrace.preserveObjectReadiness
            halternatives hsourceAlternatives)
    | .return, .return =>
        .return
    | .unreachable, .unreachable =>
        .unreachable
    | .keepObjectSet hnext _,
        .objectSet hobject hargument hsourceNext =>
        .objectSet hobject hargument
          (DeadCodeTrace.preserveObjectReadiness
            hnext hsourceNext)
    | .eraseObjectSet hnext _,
        .objectSet _ _ hsourceNext =>
        DeadCodeTrace.preserveObjectReadiness
          hnext hsourceNext
    | .keepUSizeSet hnext _, .usizeSet hobject hsourceNext =>
        .usizeSet hobject
          (DeadCodeTrace.preserveObjectReadiness
            hnext hsourceNext)
    | .eraseUSizeSet hnext _, .usizeSet _ hsourceNext =>
        DeadCodeTrace.preserveObjectReadiness
          hnext hsourceNext
    | .keepScalarSet hnext _, .scalarSet hobject hsourceNext =>
        .scalarSet hobject
          (DeadCodeTrace.preserveObjectReadiness
            hnext hsourceNext)
    | .eraseScalarSet hnext _, .scalarSet _ hsourceNext =>
        DeadCodeTrace.preserveObjectReadiness
          hnext hsourceNext
    | .setTag hnext, .setTag hobject hsourceNext =>
        .setTag hobject
          (DeadCodeTrace.preserveObjectReadiness
            hnext hsourceNext)
    | .increment hnext, .increment hobject hsourceNext =>
        .increment hobject
          (DeadCodeTrace.preserveObjectReadiness
            hnext hsourceNext)
    | .decrement hnext, .decrement hobject hsourceNext =>
        .decrement hobject
          (DeadCodeTrace.preserveObjectReadiness
            hnext hsourceNext)
    | .delete hnext, .delete hobject hsourceNext =>
        .delete hobject
          (DeadCodeTrace.preserveObjectReadiness
            hnext hsourceNext)

  /-- Object readiness is preserved in one transformed case alternative. -/
  theorem DeadAltTrace.preserveObjectReadiness
      (trace : DeadAltTrace start source finish target)
      (ready :
        ObjectRepresentationReadiness.AltReady context source) :
      ObjectRepresentationReadiness.AltReady context target :=
    match trace, ready with
    | .constructor hcode, .constructor hsourceCode =>
        .constructor
          (DeadCodeTrace.preserveObjectReadiness
            hcode hsourceCode)
    | .default hcode, .default hsourceCode =>
        .default
          (DeadCodeTrace.preserveObjectReadiness
            hcode hsourceCode)

  /--
  Pointwise object readiness is preserved across the state-threaded
  alternative-list trace.
  -/
  theorem DeadAltsTrace.preserveObjectReadiness
      (trace :
        DeadAltsTrace start source finish target)
      (ready :
        ∀ alternative ∈ source,
          ObjectRepresentationReadiness.AltReady
            context alternative) :
      ∀ alternative ∈ target,
        ObjectRepresentationReadiness.AltReady
          context alternative :=
    match trace with
    | .nil =>
        fun alternative membership => nomatch membership
    | .cons hhead htail =>
        fun alternative membership =>
          match List.mem_cons.mp membership with
          | .inl head_eq =>
              head_eq ▸
                DeadAltTrace.preserveObjectReadiness
                  hhead (ready _ (by simp))
          | .inr tailMembership =>
              DeadAltsTrace.preserveObjectReadiness
                htail
                (fun candidate candidateMembership =>
                  ready candidate
                    (by simp [candidateMembership]))
                alternative tailMembership

end

end LeanCodegen.Runtime

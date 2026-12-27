/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.Ready.Basic
public import CertiLean.EmitC.Resolve

/-!
# Readiness of every declaration of a function section

A per-declaration readiness predicate `ready context declaration` lifts to the exact declarations
retained after internalization, in the resolved context of the section (`SectionReady`), and a
per-declaration checker lifts to a checker of the whole section (`checkSection`). The object,
scalar-boxing, jump and return readiness of generated C are this construction applied to their
one-declaration predicate and checker.
-/

@[expose] public section

namespace CertiLean.EmitC.Readiness

open Lean.Compiler.LCNF

/-- Every exact declaration passed to C emission satisfies `ready` in the resolved context of the
section. -/
def SectionReady
    (ready : Direct.Context → Decl .impure → Prop)
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary) : Prop :=
  Every (ready (resolved.context runtime)) resolved.internalized.declarations.toList

/-- Check `SectionReady ready` by `check` on each exact declaration in the resolved context, in
order: the certificate, or the first error. -/
def checkSection {ε : Type} {ready : Direct.Context → Decl .impure → Prop}
    (check : (context : Direct.Context) → (declaration : Decl .impure) →
      Except ε (PLift (ready context declaration)))
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary) :
    Except ε (PLift (SectionReady ready resolved runtime)) :=
  checkEvery (check (resolved.context runtime)) resolved.internalized.declarations.toList

end CertiLean.EmitC.Readiness

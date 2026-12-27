/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.Signatures
public import CertiLean.Simulation.Concrete.Heap.Counted.Read

/-!
# The entry results of the counted signature interfaces, for primitive calls outside the module

The results of `ReadySignaturesAt`, `CountedReadModule` and `ClosureSignaturesAt` that run calls
from the arguments that the C functions take ask `DeclaredNonvoid P primitives.call`: every
primitive call at the name of a declaration of `P` is at declarations without void parameters.
This module states each of them, for every program and module, under the premise `outside` that
no primitive call has the name of a declaration of `P`, which gives `DeclaredNonvoid` by
`DeclaredNonvoid.of_outside`:
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- A call table whose entries are declarations of `P`, each under its own name, has no entry at a
primitive call's name when no declaration of `P` has that name. This gives the `primitive` field of
`ReadySignaturesAt` and of `CountedReadModule` from the field's earlier form (`outside`) and the
tables' own `member` and `name_eq` fields. -/
theorem primitiveSignatures_of_outside {program : CheckedProgram} {runtime : Runtime.Interface}
    {P : List (Decl .impure)} {primitives : Runtime.Primitives}
    {signatures : Name → Option (CallSignature program runtime)}
    (member :
      ∀ {name signature}, signatures name = some signature → signature.callee.declaration ∈ P)
    (name_eq :
      ∀ {name signature}, signatures name = some signature →
        signature.callee.declaration.name = name)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name) :
    ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → signatures name = none := by
  intro name arguments state finalState result call
  cases signature_eq : signatures name with
  | none => rfl
  | some signature =>
    exact absurd (name_eq signature_eq)
      (outside name arguments state finalState result call _ (member signature_eq))

end CertiLean.CompCert.V318.Concrete.Runtime

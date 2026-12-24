/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Body.Counted.Shaped

/-!
# A once read at a `body` leaf of a counted shaped body: rejected without the module's once
cells, taken with them

`BodyModule.validateCountedShapedOnWith` checks the `body` leaves of a counted shaped body over
the module without its ground statics and once cells, so a leaf whose witness reads a once cell
(`once index next` at a `let`) is rejected at every module, profile, object check, leaf check,
object-tag layer, shape context and callee. `BodyModule.validateCountedShapedAtWith` checks them
over the module itself: it takes the leaf at every module whose once target `index` the `let`
reads (`BodyModule.checkOnceRead`), when the leaf check takes the body and the rest passes
`BodyModule.validateAt` at `counted = true`; at a module with no once target `index` it rejects
the leaf too. Each statement holds for every program, runtime, module and callee.
-/

namespace CertiLeanTest.Body.CountedShapedCells

open Lean Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap
open CertiLean.CompCert.V318.Concrete.Runtime

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
  {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
  {objectCases : Direct.Context → ShapeContext → FVarId → Bool} {tails : Bool}
  {leaf : Code .impure → Bool}
  {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
  {module : BodyModule program functions} {layer : Option (ObjectTagLayer program runtime)}
  {shapes : ShapeContext} {P : List (Decl .impure)} {callee : GeneratedCallee program runtime}
  {index : Nat} {next : BodyWitness} {declaration : LetDecl .impure} {rest : Code .impure}

/-- Before: without the module's once cells, the validator rejects every once read at a `body`
leaf. -/
example :
    module.validateCountedShapedOnWith objectCases tails leaf profile layer shapes P callee
      (.body (.once index next)) (.let declaration rest) = false := by
  simp [BodyModule.validateCountedShapedOnWith, BodyModule.validateCountedShapedAtWith,
    BodyModule.validateAt, BodyModule.validateAtWith, BodyModule.checkAt, BodyModule.checkAtWith,
    BodyModule.checkBody,
    BodyModule.checkOnceRead, BodyModule.checkOnceReadAt]

/-- After: over the module itself, the validator takes a once read of the module's once target
`index` at a `body` leaf whose leaf check holds and whose rest passes `BodyModule.validateAt`. -/
example (read : module.checkOnceRead callee.toJoinedCallee index declaration = true)
    (leafChecked : leaf (.let declaration rest) = true)
    (restChecked : module.validateAt profile P callee true next rest = true) :
    module.validateCountedShapedAtWith objectCases tails leaf profile layer shapes P callee
      (.body (.once index next)) (.let declaration rest) = true := by
  simp only [BodyModule.validateAt, BodyModule.validateAtWith, BodyModule.checkAtWith,
    Bool.and_eq_true] at restChecked
  simp [BodyModule.validateCountedShapedAtWith, BodyModule.validateAt, BodyModule.validateAtWith,
    BodyModule.checkAtWith, BodyModule.checkBody, BodyWitness.holes, leafChecked, read, restChecked]

/-- The once target is the module's: at a module with no once target `index`, the validator over
the module rejects the once read too. -/
example (missing : module.onces[index]? = none) :
    module.validateCountedShapedAtWith objectCases tails leaf profile layer shapes P callee
      (.body (.once index next)) (.let declaration rest) = false := by
  simp [BodyModule.validateCountedShapedAtWith, BodyModule.validateAt, BodyModule.validateAtWith,
    BodyModule.checkAt, BodyModule.checkAtWith, BodyModule.checkBody, BodyModule.checkOnceRead,
    BodyModule.checkOnceReadAt, missing]

end CertiLeanTest.Body.CountedShapedCells

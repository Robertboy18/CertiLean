/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Counted.Shaped
public import CertiLean.Simulation.Concrete.Body.Scalar.ShapedValidate

/-!
# Counted members of the scalar route

`CountedShapedCallRefines.memberCallRefines`: the claim `CountedShapedCallRefines` of a body with
object `cases` and increments, from callers with `CountsReady 0`, is a member claim of the counted
scalar route (`MemberCallRefinesWith (ScalarCallReady true) (scalarMemberPost true)`) of the module
of its declaration, at every claim context: the scalar heap relation of a caller with
`ScalarCallReady true` is dropped, its counts are the premise of the counted run, and the counts
after the return are weakened to `True`.

The result holds for every program, runtime, primitives, shape context, claim context and body.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/-- A `CountedShapedCallRefines` claim of `declaration` is a member claim of the counted scalar
route of the module `[declaration]` at every claim context `claims`: from `ScalarCallReady true`
(the counts at headroom `0` of the caller) to `scalarMemberPost true`. -/
theorem CountedShapedCallRefines.memberCallRefines {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : Runtime.Primitives} {shapes : ShapeContext} {claims : ClaimContext}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines :
      CountedShapedCallRefines program runtime projectionIds primitives shapes function
        declaration code) :
    MemberCallRefinesWith (ScalarCallReady true) (scalarMemberPost true) program runtime
      projectionIds primitives shapes claims [declaration] function declaration code :=
  fun arguments state entryState bodyState result typed shaped _ _ bound execution
      reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation premise valid related casted =>
    let ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, preserved,
        finalRelation, _, valueRelation, resultTyped⟩ :=
      refines arguments state entryState bodyState result typed shaped bound execution
        reserved allocation memory argumentValues caller callerLocals callerTemps continuation
        temporary relation (And.right premise) valid related casted
    ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, preserved, finalRelation,
      trivial, valueRelation, resultTyped⟩

end CertiLean.CompCert.V318.Concrete.Runtime

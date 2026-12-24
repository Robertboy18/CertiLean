/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.Covered.ObjTag
import CertiLean.Simulation.Concrete.Heap.ReleaseShapes

/-!
# The `dec` of an owned local between object `cases` at the heap-shape invariant

A body that begins with object `cases` (`CoveredCasesReady`, `Heap/CoveredObjTag.lean`) reads a
fact `extra` at its `cases` and field reads, and carries the covered fact `CoveredFact frame owned`.
At a nonpersistent `dec x` of an owned local `x` between them, the fact after the step is any fact
that every such decrement reaches (`CoveredCasesReady.decCall`, `.decKnownCall`). For the heap-shape
invariant `HeapInvariant shapes`, the claims of the other owned locals survive the decrement
(`HeapInvariant.decrementOwned`, `Heap/ReleaseShapes.lean`):

* `CoveredCasesReady.shapedDecCall`: `dec x 1 check false none; next` is ready on the owned locals
  `owned`, a permutation of `x :: kept`, at `HeapInvariant shapes` when `next` is ready on `kept` at
  the invariant under `(shapes.restrictOwned kept).drop x`;
* `CoveredCasesReady.shapedDecKnownCall`: the same for the decrement with the known object count
  `objects < 2 ^ 32`, `dec x 1 check false (some objects)`.

Both hold for every program, function, body, frame, owned locals and shape context; the counted
simulation of such a body is `CoveredCasesReady.countedReturnRecursive`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}

/-- **The `dec` of an owned local between object `cases` at the heap-shape invariant, for all
programs.** `dec x 1 check false none; next` of an owned local `x` is `CoveredCasesReady` on the
owned locals `owned`, a permutation of `x :: kept`, at `HeapInvariant shapes`, when `next` is
ready on `kept` at the invariant under `(shapes.restrictOwned kept).drop x`: every decrement of
the value of `x` from a covered state of the invariant reaches it (`HeapInvariant.decrementOwned`).
-/
theorem CoveredCasesReady.shapedDecCall {shapes : ShapeContext}
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {owned kept : List FVarId} {objectId : FVarId} {check : Bool} {next : Code .impure}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (reorder : owned.Perm (objectId :: kept))
    (nextReady :
      CoveredCasesReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom kept
        (HeapInvariant ((shapes.restrictOwned kept).drop objectId)) next) :
    CoveredCasesReady certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom headroom owned (HeapInvariant shapes)
      (.dec objectId 1 check false none next) :=
  .decCall includes decrementRefinement header reorder
    (fun holds invariant read step => (invariant.decrementOwned (holds.1.perm reorder) read step).1)
    nextReady

/-- `CoveredCasesReady.shapedDecCall` for the decrement with the known object count
`objects < 2 ^ 32`, `dec x 1 check false (some objects)` (`lean_dec_ref_known`), for all
programs. -/
theorem CoveredCasesReady.shapedDecKnownCall {shapes : ShapeContext}
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {owned kept : List FVarId} {objectId : FVarId} {check : Bool} {objects : Nat}
    {next : Code .impure}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (fit : objects < 2 ^ 32)
    (reorder : owned.Perm (objectId :: kept))
    (nextReady :
      CoveredCasesReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom kept
        (HeapInvariant ((shapes.restrictOwned kept).drop objectId)) next) :
    CoveredCasesReady certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom headroom owned (HeapInvariant shapes)
      (.dec objectId 1 check false (some objects) next) :=
  .decKnownCall includes decrementRefinement header fit reorder
    (fun holds invariant read step => (invariant.decrementOwned (holds.1.perm reorder) read step).1)
    nextReady

end CertiLean.CompCert.V318.Concrete.Runtime

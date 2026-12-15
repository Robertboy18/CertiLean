/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.CountedAt

/-!
# Instances of the premises of the counted knot at the closure heap relation

`ReadySignaturesAt.countedCallsRefineAt` (`Simulation/Concrete/Closure/CountedAt.lean`) asks that
the typed primitive calls be runs at the counts and the closure heap relation (`primitiveRuns`)
and that the code map point every function to the block of its emitted C function
(`codePointers`, whose instance for every direct context is in `Closure/BodyReadyTo.lean` of the
tests). A primitive call relation without calls satisfies `primitiveRuns` at every function map
and code map (the first example), and the signature map that maps no name has `CountedCallsAt`
calls at every premise (the second).
-/

namespace CertiLeanTest.Closure.CountedAt

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.CompCert.V318.Concrete.Runtime

/-- A primitive call relation without calls refines at the counts and the closure heap relation,
at every function map. -/
example {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} {code : Name → Value} :
    CallsRefineAt
      (WithCounts 0 fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      program runtime projectionIds P functions fun _ _ _ _ _ => False :=
  fun _ _ _ _ _ typedCall => typedCall.2.elim

/-- The signature map that maps no name has counted calls at every premise. -/
example {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop} :
    CountedCallsAt good program runtime projectionIds primitives fun _ => none :=
  fun signature_eq => nomatch signature_eq

end CertiLeanTest.Closure.CountedAt

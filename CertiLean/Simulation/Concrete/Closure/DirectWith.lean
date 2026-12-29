/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Simulation.Concrete.Closure.CalleeRuns
public import CertiLean.Simulation.Concrete.Closure.DirectApplications

/-! # Prefix allocation in the root frame

When the caller has reserved blocks outside the heap, a fresh closure
must preserve those blocks too. The allocation proof preserves every
existing block. The caller predicate and the frame therefore survive
the same allocation for different reasons.
-/

@[expose] public section
namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.EmitC

variable {program : CheckedProgram} {base runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {code : Name → Value}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {reserved : Block → Prop}
    {rootMemory : Memory.State} {returnType : Expr}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}

/-- The root frame survives a prefix allocation by extension of its
world and preservation of every existing block. -/
theorem RootFrame.WarmWithin.keepsPrefixAllocation :
    KeepsPrefixAllocation code
      (RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation) :=
  fun _ _ a _ _ _ _ _ _ _ preserve _ _ within =>
    RootFrame.WarmWithin.existing a.extend_extends preserve within

end CertiLean.CompCert.V318.Concrete.Runtime

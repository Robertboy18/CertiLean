/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.ErasedExtern
public import CertiLean.Simulation.Concrete.Call.Module
public import CertiLean.Simulation.Concrete.Call.TableCalls
public import CertiLean.Source.Claim.NatCall

import all CertiLean.Source.Extern

/-!
# The calls of the exported `Nat` runtime functions refine

The C file calls a C function of the table `Source.Model.NatCallOp` (`lean_nat_shiftl`, a
`static inline` wrapper of `lean.h` over the exported runtime function `lean_nat_big_shiftl`,
`lean_nat_pred`, a `static inline` function of `lean.h` over `lean_nat_sub`, and the exported runtime
functions `lean_nat_pow`, `lean_nat_gcd`, `lean_nat_log2`, `lean_nat_powmod`) as a
standard extern, a `let` of an `ErasedExternCallLet`, whose definition in the program is an
`EF_external` declaration.

* `NatCallsRefineAt good program runtime projectionIds P primitives directContext caller R
  definitions`: for
  every such `let` of `caller` that calls an operation `op` of the table (`call.name = op.name`,
  `call.cName = op.symbol`), at a name that no declaration of `P` has and that has no call in
  `primitives`, with a callee that drops no parameter, every typed call of the name under `R`
  keeps the local reads and runs the Clight definition that the call names under `good` on the
  values at the present parameters (`FundefCallRunAt`). It is `TableCallsRefineAt` at
  `Source.Model.NatCallOp.table` whose `accepts` is the premise on the dropped parameters that the
  constructor `natCall` gives (no parameter is dropped, at every number of parameters) in place of
  the drop mask of the table (`List.replicate op.arity false`, which also fixes the number), so
  `TableCallsRefineAt.of_closedCall` gives it with no call at the call relations within the closed
  calls over `primitives.call` (`fun _ _ _ _ _ => id`) and over `primitives.withArrayCalls.call`
  (`Source.Model.NatCallOp.call_of_withArrayCalls`).
* `CallResultType.externType?_natCallOp`, `CallResultType.closedCall_of_checkExtern`: the result
  type check of the externs accepts no name of the table, so a closed call with the `Nat` calls of
  a name that it accepts is a closed call without them.

Proof scope: none by itself. Its instance under the MPZ tie of the contracts of
`Contract.NatCall.family` is `NatExternal.natCallsRefineAt`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

/--
`NatCallsRefineAt good program runtime projectionIds P primitives directContext caller R
definitions`: the calls of the operations of the table of the exported `Nat` runtime functions whose
C function is one of `definitions` (by default those of the program) refine under `good`.
For every `let` of `caller` that calls an operation `op` of the table as a standard extern
(`ErasedExternCallLet` whose name is `op.name` and whose C name is `op.symbol`), at a name that no
declaration of `P` has and that has no call in `primitives`, with a callee that drops no parameter,
every typed call of the name under `R` (`typedCalls`) keeps the local reads and runs the Clight
definition that the call names under `good` on the values at the present parameters
(`FundefCallRunAt`); it is `TableCallsRefineAt` at `Source.Model.NatCallOp.table` with that
`accepts`.
-/
def NatCallsRefineAt
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : CertiLean.Runtime.Primitives) (directContext : Direct.Context)
    (caller : Clight.Function)
    (R : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (definitions : List (Clight.Ident × Clight.GlobDef) := program.input.definitions) : Prop :=
  TableCallsRefineAt Source.Model.NatCallOp.table good program runtime projectionIds P primitives
    directContext caller R
    (fun _ parameters => ∀ parameter ∈ parameters, DroppedParameter parameter = false) definitions

/-- `CallResultType.externType?` has no entry at the name of an operation of the `Nat` table, so
`CallResultType.checkExtern` accepts none of them. -/
theorem CallResultType.externType?_natCallOp (op : Source.Model.NatCallOp) :
    CallResultType.externType? op.name = none := by
  cases op <;> decide +kernel

/-- **The closed calls of an extern whose result type is checked.** At the runtime model of every
primitives `q`, a closed call over `p` with the `Nat` calls of a name that
`CallResultType.checkExtern P name type` accepts is a closed call over `p`: it is
`CallResultType.closedCall_of_checkExtern_table` at the table, whose names have no entry in
`CallResultType.externType?` (`CallResultType.externType?_natCallOp`). -/
theorem CallResultType.closedCall_of_checkExtern {q p : CertiLean.Runtime.Primitives}
    {P : List (Decl .impure)} {name : Name} {type : Expr}
    {enter : (CertiLean.Runtime.model q).State → (CertiLean.Runtime.model q).State}
    {leave :
      (CertiLean.Runtime.model q).State → (CertiLean.Runtime.model q).State →
        (CertiLean.Runtime.model q).State}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} (checked : CallResultType.checkExtern P name type = true)
    (call :
      Source.closedCall (rt := CertiLean.Runtime.model q) P p.withNatCalls.call enter leave
        name arguments state finalState result) :
    Source.closedCall (rt := CertiLean.Runtime.model q) P p.call enter leave name arguments
      state finalState result :=
  CallResultType.closedCall_of_checkExtern_table (T := Source.Model.NatCallOp.table)
    CallResultType.externType?_natCallOp checked call

end CertiLean.CompCert.V318.Concrete.Runtime

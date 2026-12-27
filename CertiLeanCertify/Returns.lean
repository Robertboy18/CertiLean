/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import Lean

public import Lean

/-!
# The scalar return claims, as certify reports them

The return claims of a scalar function, `f.certified.returns`, `returnsValue` and
`returnsAtCalls`, state for all values of their binders that the call of its Clight function on
scalar arguments returns a scalar: `EndToEnd.Returns` at every runtime interface, or
`EndToEnd.ReturnsAtCalls` at one runtime interface from every call continuation, or a conjunction
of such statements (`returns`, one per way through the `cases` blocks of the body). `returnsForm?`
reads the premises and the scope of such a claim from its statement, which has no head of
`claimForm?`; `runtimeText` names the runtime interface of a statement for both.
-/

public meta section

namespace CertiLeanCertify

open Lean

/-- The runtime interface `runtime` of a statement, as the report names it: `every runtime
interface` when the statement binds it, `EndToEnd.dispatcher` at `dispatcher program`, else
`runtime <head>`. -/
def runtimeText (runtime : Expr) : String :=
  if runtime.consumeMData.isBVar then "every runtime interface"
  else if runtime.consumeMData.getAppFn.isConstOf `CertiLean.EndToEnd.dispatcher then
    "EndToEnd.dispatcher"
  else s!"runtime {runtime.consumeMData.getAppFn.constName?.getD Name.anonymous}"

/-- The premises and the scope of the scalar return claim with the statement `type`, none for
another statement or when `accepts` refuses a binder, given its type and what follows it, also of one
inside a conjunction. The report passes `isClaimVariable`, so a claim with a binder that may be a
hypothesis, or that has no value and is no argument of the function, is no return claim, and the others have no
premise. `EndToEnd.Returns` is at every
runtime interface, `EndToEnd.ReturnsAtCalls` at its runtime interface (`runtimeText`) from every
call continuation, and a conjunction has the premises of its two sides when they have one
scope. -/
partial def returnsForm? (accepts : Expr → Expr → Bool) (type : Expr) : Option (Array String × String) :=
  match type.consumeMData with
  | .forallE _ domain body _ => if accepts domain body then returnsForm? accepts body else none
  | e =>
    let arguments := e.getAppArgs
    match e.getAppFn.constName?, arguments with
    | some `CertiLean.EndToEnd.Returns, #[_, _, _, _] => some (#[], "every runtime interface")
    | some `CertiLean.EndToEnd.ReturnsAtCalls, #[_, runtime, _, _, _] =>
        some (#[], s!"{runtimeText runtime}, from every call continuation")
    | some `And, #[left, right] => do
        let (premises, scope) ← returnsForm? accepts left
        let (others, other) ← returnsForm? accepts right
        if scope == other then some (premises ++ others.filter (!premises.contains ·), scope)
        else none
    | _, _ => none

end CertiLeanCertify

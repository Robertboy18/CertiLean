/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import Lean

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

/-- Whether the binder type `domain` is a type of data, not a proposition: a sort, a function
type into such a type, or an application of a constant of `env` whose type ends in a sort that is
never `Prop`. A binder of any other type may be a hypothesis. -/
partial def dataType (env : Environment) (domain : Expr) : Bool :=
  match domain.consumeMData with
  | .sort _ => true
  | .forallE _ _ body _ => dataType env body
  | e => match e.getAppFn.constName?.bind env.find? with
    | some info => match info.type.getForallBody.consumeMData with
      | .sort level => level.isNeverZero
      | _ => false
    | none => false

/-- The premises and the scope of the scalar return claim with the statement `type`, none for
another statement: every binder of a claim is a value of a type of data (`dataType`), so the
claim has no premise, and none when a binder may be a hypothesis; `EndToEnd.Returns` is at every
runtime interface, `EndToEnd.ReturnsAtCalls` at its runtime interface (`runtimeText`) from every
call continuation, and a conjunction has the premises of its two sides when they have one
scope. -/
partial def returnsForm? (env : Environment) (type : Expr) : Option (Array String × String) :=
  match type.consumeMData with
  | .forallE _ domain body _ => if dataType env domain then returnsForm? env body else none
  | e =>
    let arguments := e.getAppArgs
    match e.getAppFn.constName?, arguments with
    | some `CertiLean.EndToEnd.Returns, #[_, _, _, _] => some (#[], "every runtime interface")
    | some `CertiLean.EndToEnd.ReturnsAtCalls, #[_, runtime, _, _, _] =>
        some (#[], s!"{runtimeText runtime}, from every call continuation")
    | some `And, #[left, right] => do
        let (premises, scope) ← returnsForm? env left
        let (others, other) ← returnsForm? env right
        if scope == other then some (premises ++ others.filter (!premises.contains ·), scope)
        else none
    | _, _ => none

end CertiLeanCertify

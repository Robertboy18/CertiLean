/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Diagnostics
import CertiLean.Tactic.Certify.Shaped
import CertiLean.EndToEnd.Closing.Join.Shaped

/-!
# The join route with object `cases` on parameters

A body with join points whose `cases` are on bytes or on object parameters, whose `let`s are
literals and other values with no call (`letShapedWith` with no call), is certified by
`Closing.Input.JoinShapedReady.shapedCallRefines` at the shape context that claims, for each object
parameter that a `cases` of the body is on, all the constructors of its inductive type. The claim
is `ShapedCallRefines` at the program `Closing.Input.headerProgram` and the projection identifiers
of the generated-main inline header.

* `claims?`: the object parameters that an object `cases` of the body is on, through its join
  points, each once with its inductive type and its constructors (`Shaped.otherClaims?` with
  `joins`);
* `shapesDoc`: the docstring of the shape context of these claims (`JoinFields.shapesE`);
* `candidate?`: a body of the evaluation under `Config.lp64` that declares a join point, has the
  parameters of the callee route and has claims;
* `readyE`: the readiness `Closing.Input.JoinShapedReady` at the shape context, from the kernel's
  evaluation of `Closing.Input.joinShapedCheck` on the input with the evaluation's identifiers
  computed from character lists (`Closing.Input.of_joinShapedCheck_of_evaluation_eq`);
* `claim`: the claim of the route and its proof from that readiness.
-/

namespace CertiLean.Tactic.Certify.JoinShaped

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The object parameters of `parameters` that an object `cases` of `code` is on, through the
bodies and continuations of its join points, each once with its inductive type and all the
constructors of that type (`Shaped.otherClaims?` with `joins`, at a discriminant that is no
parameter); `none` when the type of one of them has no such constructors or two of its `cases`
have constructors of different types. -/
def claims? (parameters : Array (Param .impure)) (code : Code .impure) :
    MetaM (Option (List (FVarId × Name × List CtorInfo))) :=
  Shaped.otherClaims? parameters ⟨.anonymous⟩ #[.default code] (joins := true)

/-- The docstring of the shape context `JoinFields.shapesE claims []` of the join route for `f`,
whose body is the constant `codeName`. -/
def shapesDoc (f codeName : Name) (claims : List (FVarId × Name × List CtorInfo)) : String :=
  s!"The shape context of the join route for `{f}`: the parameters \
    {claims.map (·.1.name)} of the object `cases` of `{codeName}` and of its join points have the \
    constructor shape with the layouts of all the constructors of their inductive types \
    {claims.map (·.2.1)} (`ObjectShape.constructor`); no other local has a shape."

/-- The claims (`claims?`) of the definition `f` of the evaluation `compiled?` under
`Config.lp64` when its body declares a join point, its parameters are those of the callee route
and it has a claim; `none` otherwise. The selection decides the route with the kernel evaluation
of the check of `readyE`. -/
def candidate? (compiled? : Option (Except Evaluation.Error Evaluation)) (f : Name) :
    MetaM (Option (List (FVarId × Name × List CtorInfo))) := do
  let some (.ok evaluation) := compiled? | return none
  let some definition := evaluation.definitions.find? (·.declaration.name == f) | return none
  let .code code := definition.declaration.value | return none
  let parameters := definition.declaration.params
  unless !CodeJoinFree.check code && (calleeParameterRejection parameters.toList).isNone do
    return none
  let some claims ← claims? parameters code | return none
  return if claims.isEmpty then none else some claims

/-- The readiness of the route for the input `inputE` at the shape context `shapesE`, its type
`Closing.Input.JoinShapedReady inputE shapesE` and its proof
`Closing.Input.of_joinShapedCheck_of_evaluation_eq` at the evaluation `evaluationBits` with the
proof `evaluationBitsEq` that it is the input's, whose check `Closing.Input.joinShapedCheck` the
kernel evaluates to `true` (`Eq.refl true`). -/
def readyE (inputE shapesE evaluationBits evaluationBitsEq : Expr) : Expr × Expr :=
  (mkApp2 (mkConst ``Closing.Input.JoinShapedReady) inputE shapesE,
    mkAppN (mkConst ``Closing.Input.of_joinShapedCheck_of_evaluation_eq)
      #[inputE, shapesE, evaluationBits, evaluationBitsEq,
        mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)])

/-- The claim of the route and its proof: `ShapedCallRefines` at
`Closing.Input.headerProgram inputE inlineE`, the runtime `Closing.Input.headerRuntime`, the
projection identifiers of the generated-main inline header and the primitives
`Source.Model.prims`, at the shape context `shapesE`, of the input's function, declaration and
body, from `Closing.Input.JoinShapedReady.shapedCallRefines` at the readiness `readyE` (a proof of
`Closing.Input.JoinShapedReady inputE shapesE`). -/
def claim (inputE inlineE shapesE readyE : Expr) : MetaM (Expr × Expr) := do
  let value := mkAppN (mkConst ``Closing.Input.JoinShapedReady.shapedCallRefines)
    #[inputE, shapesE, inlineE, readyE]
  return (← inferType value, value)

end CertiLean.Tactic.Certify.JoinShaped

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Contract.Shaped
public import CertiLean.Tactic.Certify.Join.Shaped

/-!
# The join route with object `cases` on fields of parameters

A body with join points may have an object `cases` on a local that it reads out of an object
parameter, `let y := proj[i] x` and then a `cases` on `y`, as the compiler emits a `match` on a
field of a structure parameter. The join route takes such a `cases` at a shape context that claims
for `x` the fields shape (`ObjectShape.fields`) at the positions `i` with the layouts of all the
constructors of the inductive type of the `cases`, and for each read of such a position the
constructor shape of those layouts: `letShapeOk` accepts the read, since `fieldShape` of the
fields shape at `i` is that constructor shape, and the `cases` is `constructorShaped`. The claim of
the route keeps its form, with these shapes as the parameter shapes of its premise.

* `projections` and `objectCases`: the object projections and the `cases` of a body, through the
  bodies and continuations of its join points;
* `shapes?`: the field claims of a body: the fields shapes of its parameters and the constructor
  shapes of their reads;
* `candidate?`: the field claims of a body of the evaluation under `Config.lp64` that declares a
  join point and has the parameters of the callee route;
* `shapesE` and `shapesDoc`: the shape context of the parameter claims of the join route
  (`JoinShaped.claims?`) and of the field claims, and its docstring.

It is meta code and states no theorem itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.JoinFields

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap (ObjectShape ConstructorLayout)

/-- The object projections `let y := proj[i] x` at object type of `code`, each as `(y, i, x)`, in
the order of the body, through its `let`, `inc`, `dec` and `cases` nodes and the bodies and
continuations of its join points. -/
partial def projections : Code .impure → List (FVarId × Nat × FVarId)
  | .let declaration next =>
      let here := match declaration.value with
        | .oproj index objectId =>
            if EmitC.Direct.isObjectType declaration.type then
              [(declaration.fvarId, index, objectId)]
            else []
        | _ => []
      here ++ projections next
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ => projections next
  | .jp declaration next => projections declaration.value ++ projections next
  | .cases cases => cases.alts.toList.flatMap (projections ·.getCode)
  | _ => []

/-- The `cases` of `code` with a constructor alternative, each discriminant with the constructor
of its first constructor alternative, in the order of the body, through its `let`, `inc`, `dec`
and `cases` nodes and the bodies and continuations of its join points. -/
partial def objectCases : Code .impure → List (FVarId × Name)
  | .let _ next | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ => objectCases next
  | .jp declaration next => objectCases declaration.value ++ objectCases next
  | .cases cases =>
      let here := match cases.alts.toList.findSome? fun
          | .ctorAlt info _ _ => some info.name
          | _ => none with
        | some constructor => [(cases.discr, constructor)]
        | none => []
      here ++ cases.alts.toList.flatMap (objectCases ·.getCode)
  | _ => []

/-- The field claims of the body `code` with the parameters `parameters`, outside the locals
`claimed`: each `cases` of `code` (`objectCases`) on a read `let y := proj[i] x` (`projections`)
out of a parameter `x` of object type that is not in `claimed` gives `x` the position `i` with all
the constructors of the inductive type of the `cases`'s constructor (`Shaped.typeConstructors?`).
The claims are the fields shape (`ObjectShape.fields`) of each such `x` at its positions with the
layouts of those constructors, in the order of the body, and then the constructor shape of those
layouts for each read of such a position; `none` when the type of one of the constructors has no
such constructors or two `cases` at the same position have constructors of different types. -/
def shapes? (parameters : Array (Param .impure)) (claimed : List FVarId) (code : Code .impure) :
    MetaM (Option (List (FVarId × ObjectShape))) := do
  let reads := projections code
  let roots := parameters.toList.filterMap fun parameter =>
    if EmitC.Direct.isObjectType parameter.type && !claimed.contains parameter.fvarId then
      some parameter.fvarId
    else none
  let mut positions : Array (FVarId × Array (Nat × List CtorInfo)) := #[]
  for (discriminant, constructor) in objectCases code do
    let some (_, index, root) := reads.find? (·.1 == discriminant) | continue
    unless roots.contains root do continue
    let some (.ctorInfo info) := (← getEnv).find? constructor | return none
    let some all ← Shaped.typeConstructors? info.induct | return none
    match positions.findIdx? (·.1 == root) with
    | some k =>
        let known := positions[k]!.2
        match known.find? (·.1 == index) with
        | some (_, constructors) =>
            unless constructors.map (·.name) == all.map (·.name) do return none
        | none => positions := positions.set! k (root, known.push (index, all))
    | none => positions := positions.push (root, #[(index, all)])
  let layouts (constructors : List CtorInfo) := constructors.map ConstructorLayout.ofInfo
  let fields := positions.toList.map fun (root, known) =>
    (root, ObjectShape.fields (known.toList.map fun (index, all) => (index, layouts all)))
  let readShapes := reads.filterMap fun (localId, index, root) => do
    let (_, known) ← positions.find? (·.1 == root)
    let (_, all) ← known.find? (·.1 == index)
    return (localId, ObjectShape.constructor (layouts all))
  return some (fields ++ readShapes)

/-- The field claims (`shapes?`) outside the locals `claimed` of the definition `f` of the
evaluation `compiled?` under `Config.lp64`, when its body declares a join point, its parameters are
those of the callee route and it has a field claim; `none` otherwise. -/
def candidate? (compiled? : Option (Except Evaluation.Error Evaluation)) (f : Name)
    (claimed : List FVarId) : MetaM (Option (List (FVarId × ObjectShape))) := do
  let some (.ok evaluation) := compiled? | return none
  let some definition := evaluation.definitions.find? (·.declaration.name == f) | return none
  let .code code := definition.declaration.value | return none
  let parameters := definition.declaration.params
  unless !CodeJoinFree.check code && (calleeParameterRejection parameters.toList).isNone do
    return none
  let some fields ← shapes? parameters claimed code | return none
  return if fields.isEmpty then none else some fields

/-- The shape context of the parameter claims `claims` of the join route (`JoinShaped.claims?`)
and the field claims `fields` (`shapes?`), a `ShapeContext`: for a claimed parameter, the
constructor shape with the layouts of its constructors, and for a local of `fields`, its shape
there (`ContractShaped.objectShapeE`), the first claim of a local first; no shape for another local
(`Module.shapeContextE`). -/
def shapesE (claims : List (FVarId × Name × List CtorInfo))
    (fields : List (FVarId × ObjectShape)) : MetaM Expr := do
  let parameterShapes := claims.map fun (localId, _, constructors) =>
    (localId, ObjectShape.constructor (constructors.map ConstructorLayout.ofInfo))
  Module.shapeContextE (← (parameterShapes ++ fields).mapM fun (localId, shape) => do
    return (localId, ← ContractShaped.objectShapeE shape))

/-- The docstring of the shape context `shapesE claims fields` of the join route for `f`, whose
body is the constant `codeName` (`JoinShaped.shapesDoc` with no field claim). -/
def shapesDoc (f codeName : Name) (claims : List (FVarId × Name × List CtorInfo))
    (fields : List (FVarId × ObjectShape)) : String :=
  if fields.isEmpty then JoinShaped.shapesDoc f codeName claims else
  let roots := fields.filterMap fun
    | (localId, .fields _) => some localId.name
    | _ => none
  let reads := fields.filterMap fun
    | (localId, .constructor _) => some localId.name
    | _ => none
  s!"The shape context of the join route for `{f}`: the parameters {claims.map (·.1.name)} of the \
    object `cases` of `{codeName}` and of its join points have the constructor shape with the \
    layouts of all the constructors of their inductive types {claims.map (·.2.1)} \
    (`ObjectShape.constructor`); the parameters {roots} have the fields shape \
    (`ObjectShape.fields`) at the positions that object `cases` of `{codeName}` read, with the \
    layouts of all the constructors of the types of those `cases`, and their reads {reads} at \
    those positions the constructor shape of those layouts; no other local has a shape."

end CertiLean.Tactic.Certify.JoinFields

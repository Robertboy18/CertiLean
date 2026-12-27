/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Scalar.PrefixHeader
public import CertiLean.Tactic.Certify.Join.Data

/-!
# The join route with a prefix of join points and field reads at the inline-closure header

A body whose spine starts with join declarations and `let`s, among them reads of scalar or
`usize` fields (`sproj`, `uproj`), followed by a body of the join route with projections, is
certified at the inline-closure header by
`Closing.Input.CalleeEntryReady.scalarPrefixCallRefines_header`: the field reads need the scalar
getters of the header, which the program of that header has.

* `prefixRead`: whether the spine of a body starts with join declarations and `let`s, one of them
  a scalar or `usize` field read; `JoinData.candidate` at `prefixRead` gives the candidates, which
  `Verdict.routeFlagsWithRoots` evaluates at the inline-closure header (`joinDataHeader`), where
  `selectBody` with `joinData` takes such a body when `Closing.scalarPrefixBodyCheck` accepts it;
* `claimName`, `bodyE`, `claim` and `claimDoc`: for a body with such a prefix (`reads`), the name
  of the closing theorem, the body facts `Closing.Input.ScalarPrefixBody.of_check` of the kernel's
  evaluation of `Closing.Input.scalarPrefixBodyWith`, and the claim `ScalarShapedCallRefines` of
  `Closing.Input.CalleeEntryReady.scalarPrefixCallRefines_header` at the empty shape and claim
  contexts, with its docstring; for the other candidates of `JoinData.candidate`, those of the
  join route with projections (`Closing.Input.JoinStepsBody.of_check`, `JoinData.claim` and
  `JoinData.claimDoc`).
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify.ScalarPrefix

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap (ObjectShape)

/-- Whether the spine of an impure LCNF body starts with join declarations and `let`s, one of
them a read of a scalar field (`sproj`) or a `usize` field (`uproj`): the prefix of the bodies
that `Closing.scalarPrefixBodyCheck` takes. -/
def prefixRead : Code .impure → Bool
  | .let declaration next =>
    (match declaration.value with
      | .sproj .. | .uproj .. => true
      | _ => false) || prefixRead next
  | .jp _ next => prefixRead next
  | _ => false

/-- The name of the closing theorem at the inline-closure header of a candidate of
`JoinData.candidate` with the body `code`: `scalarPrefixCallRefines_header` when its spine starts
with field reads (`prefixRead`), else `joinDataRefine_header`. -/
def claimName (code : Code .impure) : String :=
  if prefixRead code then "CalleeEntryReady.scalarPrefixCallRefines_header"
  else "CalleeEntryReady.joinDataRefine_header"

/-- The body facts of the input `inputE` at the `let` check `extraCheckE` and the arities `arityE`,
from the kernel's evaluation of the body check to `true` (`isTrue` gives the proof of `e = true`
that the kernel checks): with `reads` (a spine that starts with field reads),
`Closing.Input.ScalarPrefixBody.of_check` at `Closing.Input.scalarPrefixBodyWith`, else
`Closing.Input.JoinStepsBody.of_check` at `Closing.Input.joinStepsBodyWith`. -/
def bodyE (reads : Bool) (inputE extraCheckE arityE : Expr) (isTrue : Expr → Expr) : Expr :=
  let (facts, check) := if reads
    then (``Closing.Input.ScalarPrefixBody.of_check, ``Closing.Input.scalarPrefixBodyWith)
    else (``Closing.Input.JoinStepsBody.of_check, ``Closing.Input.joinStepsBodyWith)
  mkAppN (mkConst facts)
    #[inputE, extraCheckE, arityE, isTrue (mkAppN (mkConst check) #[inputE, extraCheckE, arityE])]

/-- The claim of the route and its proof, with `reads` (a spine that starts with field reads):
`ScalarShapedCallRefines` at `JoinData.programE inputE inlineE`, the runtime
`Closing.Input.headerRuntime`, the generated-main projection identifiers, the top-half primitives
and the empty shape and claim contexts, of the function `functionE`, the declaration
`declarationE` in the module `declarationsE` and the body `codeE`, from
`Closing.Input.CalleeEntryReady.scalarPrefixCallRefines_header` at the readiness `readyE`, the
links `linksE` with their proof `linkedE`, the call table `moduleE` and the body facts `bodyE`;
without `reads`, `JoinData.claim` of the same arguments. -/
def claim (reads : Bool) (inputE inlineE readyE linksE linkedE moduleE bodyE declarationsE
    functionE declarationE codeE : Expr) : MetaM (Expr × Expr) := do
  unless reads do
    return ← JoinData.claim inputE inlineE readyE linksE linkedE moduleE bodyE declarationsE
      functionE declarationE codeE
  let idsE ← mkProjection
    (mkConst ``CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers)
    `projection
  let shapesE ← withLocalDeclD `localId (mkConst ``FVarId) fun localId =>
    mkLambdaFVars #[localId] (mkApp (mkConst ``Option.none [0]) (mkConst ``ObjectShape))
  let claimType := mkApp2 (mkConst ``Prod [0, 0]) (mkApp (mkConst ``List [0]) (mkConst ``Nat))
    (mkConst ``ObjectShape)
  let claimsE ← withLocalDeclD `localId (mkConst ``FVarId) fun localId =>
    mkLambdaFVars #[localId] (mkApp (mkConst ``List.nil [0]) claimType)
  let type := mkAppN (mkConst ``ScalarShapedCallRefines)
    #[JoinData.programE inputE inlineE,
      mkApp2 (mkConst ``Closing.Input.headerRuntime) inputE inlineE, idsE,
      mkConst ``CertiLean.Source.Model.prims, shapesE, claimsE, declarationsE, functionE,
      declarationE, codeE]
  let value := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.scalarPrefixCallRefines_header)
    #[inputE, readyE, inlineE, linksE, linkedE, moduleE, bodyE, shapesE, claimsE]
  return (type, value)

/-- The docstring of the claim of `claim` for `f`, whose declaration is `declaration`, with
`reads` (else `JoinData.claimDoc`). -/
def claimDoc (reads : Bool) (f declaration : Name) : String :=
  let ns := f ++ `certified
  if !reads then JoinData.claimDoc f declaration else
  s!"The Clight function `{ns ++ `function}` of the program \
    `Closing.Input.headerProgram {ns ++ `input} {ns ++ `inline_closure}` refines the impure LCNF \
    body `{ns ++ `code}` of the declaration `{declaration}` of `{f}`, whose spine starts with join \
    points and reads of scalar or usize fields, with its calls closed, at the runtime \
    `Closing.Input.headerRuntime` and the projection identifiers of the generated-main inline \
    header, from every caller memory that holds the scalar and usize areas of the constructor \
    objects of the source heap (`ScalarShapedCallRefines` at the empty shape and claim \
    contexts). The kernel evaluates the body check `Closing.Input.scalarPrefixBodyWith` with the \
    `let` check `joinStepCheck` at the profile `BodyProfile.header` and the call table of the \
    header targets over the lookup of the links."

end CertiLean.Tactic.Certify.ScalarPrefix

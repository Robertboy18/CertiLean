/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Joined.Header
public import CertiLean.Tactic.Certify.Diagnostics
public import CertiLean.Tactic.Certify.JoinedModule

/-!
# The join route with projections at the inline-closure header

A body with join points whose `let`s are calls, literals, boxes, constructors, field projections
and unboxes (`JoinDataStep`) is certified by the join route with call `let`s at the inline-closure
header: the projection and unbox `let`s need the projection identifiers of the generated-main
inline header, which only the profile `BodyProfile.header` of that header has.

* `candidate`: whether the body of `f` in the evaluation under `Config.lp64` declares a join
  point, has a projection or unbox `let` (`hasDataLet`, or the `let`s of another test), only the
  nodes of the join route with call `let`s (`JoinedModule.joinNodes`), and the parameters of the
  callee route;
  `certifyRecordedCostingWithRoots` evaluates a candidate that the selection under `Config.lp64`
  rejects under `Config.lp64InlineClosure`, and the selection (`selectBody` with `joinData`) takes
  it for the join route with call `let`s with `Closing.joinCallsBodyCheck` at `data`;
* `programE`, `profileE`, `checkE`, `claim` and `claimDoc`: the program
  `Closing.Input.headerProgram`, the profile `BodyProfile.header` of the build of the header, the
  `let` check `joinStepCheck`, and the claim `ModuleCallRefinesAt` of
  `Closing.Input.CalleeEntryReady.joinDataRefine_header` with its docstring.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify.JoinData

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Whether an impure LCNF body has a projection or unbox `let`, through its join bodies and its
alternatives. -/
partial def hasDataLet : Code .impure → Bool
  | .let declaration next =>
    (match declaration.value with
      | .oproj .. | .unbox _ => true
      | _ => false) || hasDataLet next
  | .jp declaration next => hasDataLet declaration.value || hasDataLet next
  | .cases cases => cases.alts.any fun alternative => hasDataLet alternative.getCode
  | _ => false

/-- Whether the definition `f` of the evaluation `compiled?` under `Config.lp64` is a candidate of
a join route at the inline-closure header with the `let`s that `lets` finds: its body declares a
join point, passes `lets` (`hasDataLet` for the join route with projections) and has only the
nodes of the join route with call `let`s (`JoinedModule.joinNodes`), and its parameters are those
of the callee route. -/
def candidate (lets : Code .impure → Bool) (compiled? : Option (Except Evaluation.Error Evaluation))
    (f : Name) : Bool :=
  match compiled? with
  | some (.ok evaluation) =>
    match evaluation.definitions.find? (·.declaration.name == f) with
    | some definition =>
      match definition.declaration.value with
      | .code code =>
        !CodeJoinFree.check code && lets code && JoinedModule.joinNodes code &&
          (calleeParameterRejection definition.declaration.params.toList).isNone
      | .extern _ => false
    | none => false
  | _ => false

/-- The program `Closing.Input.headerProgram input inline` of the input `inputE` with the proof
`inlineE` that it is evaluated with the inline-closure header. -/
def programE (inputE inlineE : Expr) : Expr :=
  mkApp2 (mkConst ``Closing.Input.headerProgram) inputE inlineE

/-- The profile `BodyProfile.header` of the build of the inline-closure header of the input
`inputE` (`Closing.Input.inlineHeader_build_eq` at `inlineE`), at the globals `globalsE`. -/
def profileE (inputE inlineE globalsE : Expr) : MetaM Expr :=
  mkAppM ``BodyProfile.header
    #[mkApp (mkConst ``Closing.Input.programCertificate) inputE,
      mkApp (mkConst ``List.nil [0]) (mkConst ``String),
      mkApp2 (mkConst ``Closing.Input.inlineHeader_build_eq) inputE inlineE, globalsE]

/-- The `let` check `joinStepCheck profile module P input.directContext input.function` of the
input `inputE` at the profile `profileE`, the call table `moduleE` and the declarations
`declarationsE`. -/
def checkE (inputE profileE moduleE declarationsE : Expr) : MetaM Expr :=
  mkAppM ``joinStepCheck
    #[profileE, moduleE, declarationsE, mkApp (mkConst ``Closing.Input.directContext) inputE,
      mkApp (mkConst ``Closing.Input.function) inputE]

/-- The claim of the route and its proof: `ModuleCallRefinesAt` at `programE inputE inlineE`, the
runtime `Closing.Input.headerRuntime` and the generated-main projection identifiers, of the
function `functionE`, the declaration `declarationE` in the module `declarationsE` and the body
`codeE`, from `Closing.Input.CalleeEntryReady.joinDataRefine_header` at the readiness `readyE`,
the links `linksE` with their proof `linkedE`, the call table `moduleE` and the body facts
`bodyE`. -/
def claim (inputE inlineE readyE linksE linkedE moduleE bodyE declarationsE functionE declarationE
    codeE : Expr) : MetaM (Expr × Expr) := do
  let idsE ← mkProjection
    (mkConst ``CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers)
    `projection
  let type := mkAppN (mkConst ``ModuleCallRefinesAt)
    #[programE inputE inlineE, mkApp2 (mkConst ``Closing.Input.headerRuntime) inputE inlineE, idsE,
      declarationsE, functionE, declarationE, codeE]
  let value := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.joinDataRefine_header)
    #[inputE, readyE, inlineE, linksE, linkedE, moduleE, bodyE]
  return (type, value)

/-- The docstring of the claim of `claim` for `f`, whose declaration is `declaration`. -/
def claimDoc (f declaration : Name) : String :=
  let ns := f ++ `certified
  s!"The Clight function `{ns ++ `function}` of the program \
    `Closing.Input.headerProgram {ns ++ `input} {ns ++ `inline_closure}` refines the impure LCNF \
    body `{ns ++ `code}` of the declaration `{declaration}` of `{f}`, which declares join points \
    and projects fields or unboxes, with its calls closed, at the runtime \
    `Closing.Input.headerRuntime` and the projection identifiers of the generated-main inline \
    header (`EndToEnd.ModuleCallRefinesAt`). The kernel evaluates the body check \
    `Closing.Input.joinStepsBodyWith` with the `let` check `joinStepCheck` at the profile \
    `BodyProfile.header` and the call table of the header targets."

end CertiLean.Tactic.Certify.JoinData

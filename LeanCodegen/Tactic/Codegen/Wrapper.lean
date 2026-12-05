/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Closing.Wrapper
import LeanCodegen.Tactic.Codegen.Shaped

/-!
# The wrapper route of `certify_codegen`

A body `let y := g arguments; return x` of the callee route is a candidate of the wrapper route
(`candidate?`) when `g` is the only other definition of the evaluation that it reaches
(`Module.members?`), the body of `g` is a candidate of the shaped route without call targets
(`Shaped.candidate?`), and the argument at the parameter of `g` that its object `cases` is on is a
parameter of the body. The wrapper `f` calls `g` and then returns a local value `x`, which need
not be the result `y` of the call. The body of `T.ctorIdx`, for an inductive type `T` with a
parameter, which calls `T.ctorIdx._redArg` and returns its result, is one. `certify?` adds, for
`g`:

* `f.codegen.callee.g.input`, evaluated with the inline-closure header, and
  `f.codegen.callee.g.ready`, its readiness for the line route (`Module.addMembers`);
* `f.codegen.callee.g.function`, `f.codegen.callee.g.declaration` and `f.codegen.callee.g.code`,
  and the theorems of the shaped route of `g` under `f.codegen.callee.g` (`Shaped.certify?`), the
  last `f.codegen.callee.g.refines`: `ShapedCallRefines` of the Clight function of `g`;

and, for `f`:

* `f.codegen.inline_closure`: the input is evaluated with the inline-closure header;
* `f.codegen.body_ready`: the body of `f` is certified over its generated callee at the program
  and the runtime interface of that header (`CalleeBodyReady`) in the module `[g]`, by one kernel
  evaluation of `BodyModule.validate` under the profile `BodyProfile.header`
  (`Module.memberBodyReady`);
* `f.codegen.shapes`: the shape context that claims, for the parameter of `f` that `f` passes at
  the parameter of the `cases` of `g`, the shape that `f.codegen.callee.g.shapes` claims for that
  parameter, and nothing for the other locals;
* `f.codegen.refines`: `ShapedModuleCallRefines` of the Clight function of `f` over the
  declaration of `g` (`Closing.Input.wrapperCallRefines`); the form of the body and
  `argumentsFit` are checked by the kernel, by `rfl`.

The claim is at level 1, with the premises `Shaped.premises` at the entry. The route states no
total. `certify?` returns `none`, with the environment restored, when it does not take the body.
-/

namespace LeanCodegen.Tactic.Codegen.Wrapper

open Lean Meta Elab
open Lean.Compiler.LCNF
open LeanCodegen.EndToEnd
open LeanCodegen.EmitC
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.Simulation.Concrete.Heap (ObjectShape)

/-- A candidate of the wrapper route: the callee `g` of the body, the candidate of the shaped
route in the body of `g`, and the parameter of the body passed at the parameter of its `cases`. -/
structure Candidate where
  /-- The name of `g`. -/
  callee : Name
  /-- The candidate of the shaped route in the body of `g`. -/
  shaped : Shaped.Candidate
  /-- The parameter of the body passed at the parameter of the `cases` of `g`. -/
  argument : FVarId

/-- The candidate of the wrapper route in the definition `f` of the evaluation `compiled?` under
`Config.lp64` (see the module documentation), or `none`; `none` when the body is a candidate of
the shaped route (`shaped?`). -/
def candidate? (f : Name) (compiled? : Option (Except Evaluation.Error Evaluation))
    (shaped? : Option Shaped.Candidate) : MetaM (Option Candidate) := do
  let (none, some (.ok evaluation)) := (shaped?, compiled?) | return none
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f) | return none
  let some definition := evaluation.definitions[index]? | return none
  let .code code := definition.declaration.value | return none
  let .let declaration (.return _) := code | return none
  let .fap callee arguments := declaration.value | return none
  let some j := evaluation.definitions.findIdx? (·.declaration.name == callee) | return none
  unless Module.members? evaluation index == some [index, j] do return none
  let some member := evaluation.definitions[j]? | return none
  let .code memberCode := member.declaration.value | return none
  let some shaped ← Shaped.candidate? member.declaration.params memberCode | return none
  let some position := member.declaration.params.findIdx? (·.fvarId == shaped.discriminant)
    | return none
  let some (.fvar argument) := arguments[position]? | return none
  unless definition.declaration.params.any (·.fvarId == argument) do return none
  return some { callee, shaped, argument }

/-- The wrapper route for the candidate `candidate?` (see the module documentation), with the
module data `module` of `f` whose members are `[index]` for the position `index` of `f` in the
evaluation: `some` with the theorems it adds, or `none`, with the environment restored, when it
does not take the body. The constants `input`, `ready`, `program`, `function`, `declaration` and
`code` under `f.codegen` exist, `input` is evaluated with the inline-closure header, and `ready`
is the `LineCalleeReady` of `input`. -/
def certify? (hooks : Module.Hooks) (candidate? : Option Candidate) (module : Module.Context) :
    TermElabM (Option Shaped.Outcome) := do
  let some candidate := candidate? | return none
  let [index] := module.members | return none
  let f := module.f
  let ns := f ++ `codegen
  let g := candidate.callee
  let some j := module.evaluation.definitions.findIdx? (·.declaration.name == g) | return none
  unless Module.members? module.evaluation index == some [index, j] do return none
  let module := { module with members := [index, j] }
  let inputE := mkConst (ns ++ `input)
  let readyName := ns ++ `ready
  let refinesName := ns ++ `refines
  let env ← getEnv
  try
    let calleeNs := ns ++ `callee ++ g
    -- `g`: its input, its readiness and the shaped route under `calleeNs`.
    let (members, memberCosts) ← Module.addMembers hooks module true
    let #[member] := members | throwError "wrapper: {f} reaches more than {g}"
    for (suffix, projection, text) in [(`function, ``Closing.Input.function, "Clight function"),
        (`declaration, ``Closing.Input.declaration, "impure LCNF declaration"),
        (`code, ``Closing.Input.code, "impure LCNF body")] do
      let value := mkApp (mkConst projection) member.input
      hooks.addDefinition (calleeNs ++ suffix) (← inferType value) value
        s!"The {text} of the C definition of `{g}`, the callee of `{f}` on the wrapper route."
    let some memberOutcome ← Shaped.certify? hooks
        { f := g, line := true, candidate := candidate.shaped, inputE := member.input,
          functionE := mkConst (calleeNs ++ `function),
          declarationE := mkConst (calleeNs ++ `declaration),
          codeE := mkConst (calleeNs ++ `code), readyName := calleeNs ++ `ready,
          refinesName := calleeNs ++ `refines, ns? := some calleeNs }
      | throwError "wrapper: the shaped route does not take the body of {g}"
    -- `f`: its inline-closure proof, its `ReadyCallee` over `[g]` and its shapes.
    let inlineName := ns ++ `inline_closure
    let inline ← hooks.addTheorem inlineName
      (← mkEq (mkApp (mkConst ``Closing.Input.inlineClosure) inputE) (mkConst ``Bool.true))
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      s!"The input `{ns ++ `input}` of `{f}` is evaluated with the inline-closure header \
        (`Config.lp64InlineClosure`)."
    let inlineE := mkConst inlineName
    let partialE := mkAppN (mkConst ``Closing.Input.wrapperCallRefines)
      #[inputE, inlineE, member.input]
    -- The arguments of `ReadyCallee` in `ready` and the statement of `notExtern`; neither depends
    -- on the other premises.
    let (readyArguments, notExternType) ←
      forallBoundedTelescope (← inferType partialE) (some 9) fun binders _ => do
        let #[_, _, _, _, notExtern, _, ready, _, _] := binders
          | throwError "wrapper: unexpected statement of Closing.Input.wrapperCallRefines"
        pure ((← inferType ready).getAppArgs, ← inferType notExtern)
    let count := readyArguments.size
    unless count ≥ 8 do throwError "wrapper: unexpected premise of Closing.Input.wrapperCallRefines"
    let certificateE := readyArguments[count - 8]!
    let programE := readyArguments[count - 7]!
    let runtimeE := readyArguments[count - 6]!
    let idsE := readyArguments[count - 5]!
    let declarationsE := readyArguments[count - 4]!
    let primitivesE := readyArguments[count - 3]!
    let functionsE := readyArguments[count - 2]!
    if (readyArguments.push notExternType).any (·.hasFVar) then
      throwError "wrapper: the premises of Closing.Input.wrapperCallRefines depend on each other"
    let profileE ← mkAppM ``BodyProfile.header
      #[certificateE, ← mkListLit (mkConst ``String) [], ← mkAppM ``inlineHeader_eq #[inlineE],
        mkApp (mkConst ``GlobalInfo.ofDecls) declarationsE]
    let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
      #[none, none, none, none, none, none, none, none, certificateE]
    let targetType := mkApp2 (mkConst ``CallTarget) programE functionsE
    let moduleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
      (← mkListLit targetType ((← Module.memberTargets #[member] functionsE namesNodupE) programE))
    let bodyReadyName := ns ++ `body_ready
    let (readyE, bodyReady) ← Module.memberBodyReady hooks
      { name := f, input := inputE, ready := mkConst readyName,
        bodyReady := bodyReadyName }
      certificateE programE runtimeE idsE profileE moduleE declarationsE primitivesE functionsE
      #[some g] fun witness =>
        s!"The body of `{f}`, which calls `{g}` and then returns a local value, is certified \
          over its generated callee at the program and the runtime interface of the \
          inline-closure header (`CalleeBodyReady`) in the module of the declaration \
          `{calleeNs ++ `declaration}` and the function map `Closing.moduleFunctions` of `{f}` \
          and `{g}`: one kernel evaluation of `BodyModule.validate` under the profile \
          `BodyProfile.header` on the witness `{witness}` (`BodyModule.validate_sound`)."
    let shapesName := ns ++ `shapes
    let discriminant := candidate.shaped.discriminant
    let shapesValue ← withLocalDeclD `localId (mkConst ``FVarId) fun localId => do
      let test ← mkAppM ``BEq.beq
        #[localId, mkApp (mkConst ``FVarId.mk) (toExpr candidate.argument.name)]
      mkLambdaFVars #[localId] (← mkAppM ``cond
        #[test, mkApp (mkConst memberOutcome.shapesName)
            (mkApp (mkConst ``FVarId.mk) (toExpr discriminant.name)),
          mkApp (mkConst ``Option.none [.zero]) (mkConst ``ObjectShape)])
    hooks.addDefinition shapesName (← inferType (mkConst memberOutcome.shapesName)) shapesValue
      s!"The shape context of the wrapper route for `{f}`: the parameter \
        `{candidate.argument.name}`, which `{f}` passes at the parameter \
        `{discriminant.name}` of the object `cases` of `{g}`, has the shape that \
        `{memberOutcome.shapesName}` claims for that parameter; no other local has a shape."
    -- The body `let y := g arguments; return x` of `f`, by the kernel's reduction.
    let (``Code.let, #[_, declE, nextE]) := (← Body.kernelWhnf (mkConst (ns ++ `code))).getAppFnArgs
      | throwError "wrapper: the body of {f} is not a let"
    let (``Code.return, #[_, xE]) := (← Body.kernelWhnf nextE).getAppFnArgs
      | throwError "wrapper: the body of {f} does not return after its let"
    let valueE := mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) declE
    let (``LetValue.fap, #[_, _, argumentsE, _]) := (← Body.kernelWhnf valueE).getAppFnArgs
      | throwError "wrapper: the let of {f} is not a full application"
    let memberDeclaration := mkApp (mkConst ``Closing.Input.declaration) member.input
    let memberValueE := mkApp2 (mkConst ``Decl.value) (mkConst ``Purity.impure) memberDeclaration
    let fit := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    let proof := mkAppN (mkConst ``Closing.Input.wrapperCallRefines)
      #[inputE, inlineE, member.input, mkConst memberOutcome.shapesName, mkConst shapesName,
        mkConst (calleeNs ++ `refines), ← mkEqRefl memberValueE,
        ← mkDecideProof notExternType, Module.lookupOf member, readyE,
        ← mkEqRefl (mkApp (mkConst ``Closing.Input.function) inputE),
        ← mkEqRefl (mkApp (mkConst ``Closing.Input.code) inputE), declE, argumentsE, xE,
        ← mkEqRefl (mkApp (mkConst ``Closing.Input.code) inputE), ← mkEqRefl valueE, fit]
    let type ← instantiateMVars (← inferType proof)
    let fn := type.getAppFn
    let arguments := type.getAppArgs
    let size := arguments.size
    unless fn.isConstOf ``ShapedModuleCallRefines && size == 9 do
      throwError "wrapper: Closing.Input.wrapperCallRefines does not conclude \
        ShapedModuleCallRefines"
    let refinesType := mkAppN fn
      ((((arguments.set! (size - 4)
        (← mkListLit (← inferType memberDeclaration) [mkConst (calleeNs ++ `declaration)])).set!
        (size - 3) (mkConst (ns ++ `function))).set! (size - 2)
        (mkConst (ns ++ `declaration))).set! (size - 1) (mkConst (ns ++ `code)))
    let refines ← hooks.addTheorem refinesName refinesType proof
      s!"The Clight function `{ns ++ `function}` refines the impure LCNF body `{ns ++ `code}` of \
        the declaration `{ns ++ `declaration}` of `{f}`, which calls `{g}` and then returns a \
        local value, in the model of the closed calls of `[{calleeNs ++ `declaration}]` over \
        the top-half primitives, over the program of its C file checked against the \
        inline-closure header and the data runtime layers over `EndToEnd.dispatcherBase` \
        (`ShapedModuleCallRefines`, claim level 1 with the premises \
        {Shaped.premises shapesName}): every terminating run of the body from arguments of the \
        parameter types with those shapes, in a heap below its frontier, is a `ClightCallRun` \
        of the function whose result has the generated type of the declaration's result type \
        (`Closing.Input.wrapperCallRefines` from `{calleeNs ++ `refines}` and \
        `{bodyReadyName}`, with the form of the body and `argumentsFit` checked by `rfl`)."
    return some
      { shapesName, witness := memberOutcome.witness
        theorems := memberCosts ++ memberOutcome.theorems ++
          #[(inlineName, inline), (bodyReadyName, bodyReady), (refinesName, refines)] }
  catch _ =>
    setEnv env
    return none

end LeanCodegen.Tactic.Codegen.Wrapper

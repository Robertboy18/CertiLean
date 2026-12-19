/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Verdict
import CertiLean.EndToEnd.Closing.ClosureForward

namespace CertiLean.Tactic.Certify
open Lean Meta Elab
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd

/-- Validate one forwarding call followed by a return. Only the target belongs to the
closed module, so its call index is zero. The wrapper uses the same header and
closure runtime as the target. The validator checks the emitted call and return. -/
private def wrapperBodyReady (input ready member memberReady inlineProof applyClosure : Expr) (name : Name)
    (writes : Nat) :
    MetaM (Expr × Expr × Expr) := do
  let certificate := mkApp (mkConst ``Closing.Input.programCertificate) input
  let program := mkApp2 (mkConst ``Closing.Input.headerProgram) member inlineProof
  let runtime := mkApp2 (mkConst ``ClosureApplicationRuntimeLayer.extend) program
    (mkApp2 (mkConst ``Closing.Input.headerRuntime) member inlineProof)
  let declaration := mkApp (mkConst ``Closing.Input.declaration) member
  let declarations ← mkListLit (← inferType declaration) [declaration]
  let globals := mkApp (mkConst ``GlobalInfo.ofDecls) declarations
  let prim := mkApp2 (mkConst ``CertiLean.Runtime.Primitives.withPartialApply)
    (mkApp2 (mkConst ``CertiLean.Runtime.Primitives.withApplyClosure)
      (mkConst ``Source.Model.prims) applyClosure) globals
  let profile ← mkAppM ``BodyProfile.closureHeader #[certificate,
    ← mkListLit (mkConst ``String) [], ← mkAppM ``inlineHeader_eq #[inlineProof], globals, applyClosure]
  let ids := (← inferType profile).getAppArgs[2]!
  let functions := mkApp (mkConst ``Closing.moduleFunctions)
    (← mkListLit (mkConst ``Closing.Input) [member])
  let target : Module.Member := ⟨name, member, memberReady, .anonymous⟩
  let nodup ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none, certificate]
  let targets ← Module.memberTargets #[target] functions nodup
  let table := mkApp3 (mkConst ``BodyModule.ofTargets) program functions
    (← mkListLit (mkApp2 (mkConst ``CallTarget) program functions) (targets program))
  let top ← Module.generatedCalleeE true input ready program runtime
  let code := mkApp (mkConst ``Closing.Input.code) input
  let witness ← Body.witnessExpr (Nat.repeat .value writes (.call 0 .leaf))
  let valid ← mkAppM ``BodyModule.validate #[profile, table, declarations, top, witness, code]
  let type ← mkAppM ``CalleeBodyReady
    #[certificate, program, runtime, ids, declarations, prim, functions, top, code]
  let goal ← mkFreshExprMVar type
  Body.applyWith goal.mvarId! ``BodyModule.validate_sound
    #[← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (← mkEq valid (mkConst ``Bool.true))]
  return (functions, Module.lookupOf target, ← instantiateMVars goal)
end CertiLean.Tactic.Certify

namespace CertiLean.Tactic.Certify.Forward
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd

/-- Skip only scalar constructor bindings. The emitted-body validator later checks
each binding, including the tag bound and object type. -/
private partial def forwardingTarget? : Code .impure → Option Name
  | .let d rest => do
    match d.value with
    | .ctor info _ => guard info.isScalar; forwardingTarget? rest
    | .fap target _ =>
      let .return x := rest | none
      guard (x == d.fvarId)
      return target
    | _ => none
  | _ => none

/-- Recover the exact bindings from the checked input. The result reconstructs
the code for the kernel equality and determines the number of value witnesses. -/
private partial def initializers (code : Expr) : MetaM (Expr × Nat × Expr × Expr) := do
  let (``Code.let, #[_, d, next]) := (← Body.kernelWhnf code).getAppFnArgs
    | throwError "expected let"
  let v := mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) d
  if let (``LetValue.ctor, #[_, info, args, _]) := (← Body.kernelWhnf v).getAppFnArgs then
    let (rest, n, call, result) ← initializers next
    let step := mkAppN (mkConst ``ForwardScalars.step)
      #[d, info, args, ← mkEqRefl v, ← mkEqRefl (mkConst ``Bool.true), rest]
    return (step, n + 1, call, result)
  let (``Code.return, #[_, x]) := (← Body.kernelWhnf next).getAppFnArgs
    | throwError "expected return"
  return (mkConst ``ForwardScalars.done, 0, d, x)

/-- Screen recordings before evaluating the inline header. Only a direct call
returning the helper's result can use the singleton validation witness. -/
def candidate? (f : Name) (recording : Recording) : Option (Name × Nat) := do
  let outer ← recording.localDeclarations.find? (·.name == f)
  let .code code := outer.value | none
  let target ← forwardingTarget? code
  guard (target != f)
  let inner ← recording.localDeclarations.find? (·.name == target)
  let .code body := inner.value | none
  guard (Counted.takesTails target body)
  return (target, code.size)

/-- Check the wrapper and the loop using one recording and one checked evaluation. -/
def build (f target : Name) (e : Evaluation) (nodes : Nat) : DecisionM Certified := do
  let some i := e.definitions.findIdx? (·.declaration.name == f)
    | reject "S (selection)" s!"missing wrapper {f}"
  let some j := e.definitions.findIdx? (·.declaration.name == target)
    | reject "S (selection)" s!"missing loop {target}"
  let ns := certileanNamespace (← getEnv) f
  let spent ← IO.mkRef (0, #[])
  let (evaluation, filtered, bits, bitsEq, initial) ← checkEvaluation spent f ns true (.ok e)
  if filtered then reject "S (selection)" "filtered program"
  let ctx : Module.Context :=
    { f, evaluation, members := [i,j], recordE := mkConst (ns ++ `record),
      evaluationE := mkConst (ns ++ `evaluation), validE := mkConst (ns ++ `valid),
      checksE := mkConst (ns ++ `checks), evaluationBits := bits, evaluationBitsEq := bitsEq }
  let beats ← IO.mkRef initial
  let names ← IO.mkRef (#[] : Array Name)
  inPhase "G (forward)" <| withOptions (maxRecDepth.set · recordingRecDepth) do
    let hooks : Module.Hooks := {
      addDefinition := fun n t v d => addDefinition n t v d
      addTheorem := fun n t v d => do
        let mark ← Mark.now
        let kernel ← addTheorem n t v d
        let label := (n.replacePrefix ns .anonymous).toString
        let step ← StepCost.since mark label [n] kernel
        spent.modify fun (nodes, costs) => (nodes, costs.push step)
        names.modify (·.push n)
        beats.modify (·.push (label, kernel.heartbeats))
        return kernel.heartbeats }
    let definitions := mkApp (mkConst ``Evaluation.definitions) ctx.evaluationE
    let lt ← mkDecideProof (← mkLt (mkRawNatLit i) (← mkAppM ``List.length #[definitions]))
    hooks.addDefinition (ns ++ `input) (mkConst ``Closing.Input)
      (mkAppN (mkConst ``Closing.Input.ofChecks)
        #[ctx.recordE, ctx.evaluationE, mkConst ``Bool.true, ctx.validE, ctx.checksE, mkRawNatLit i, lt])
      s!"Checked wrapper entry for {f}."
    let input := mkConst (ns ++ `input)
    for (suffix, proj) in [(`program, ``Closing.Input.program), (`function, ``Closing.Input.function),
        (`declaration, ``Closing.Input.declaration), (`code, ``Closing.Input.code)] do
      let value := mkApp (mkConst proj) input
      hooks.addDefinition (ns ++ suffix) (← inferType value) value s!"Checked {suffix} of {f}."
    discard <| Module.addLineReady hooks ctx f (ns ++ `ready) input
    let (g, inner, member) ← Module.addMemberInput hooks ctx true j
    discard <| Module.addLineReady hooks ctx g (inner ++ `ready) member
    let loop : Counted.Context :=
      { f := g, line := true, header := true, inputE := member,
        paramsE := mkApp (mkConst ``Closing.Input.declaration) member,
        programE := mkApp (mkConst ``Closing.Input.program) member,
        functionE := mkApp (mkConst ``Closing.Input.function) member,
        codeE := mkApp (mkConst ``Closing.Input.code) member,
        readyName := inner ++ `ready, bodyReadyName := inner ++ `body_ready,
        refinesName := inner ++ `refines }
    discard <| Counted.certifyTails hooks loop
    let proof := mkConst loop.refinesName
    forallTelescope (← inferType proof) fun xs conclusion => do
      -- The roots theorem bundles the call refinement with the entry conditions.
      let #[_, _, _, _, _, _, _, _, pointers, _] := xs
        | throwError "unexpected closure loop premises"
      unless conclusion.isAppOfArity ``ModuleEntryClosureSpinesRootsRefines 16 do
        throwError "expected a closure loop with spine roots"
      let claim := mkProj ``And 1 (mkProj ``And 0 (mkProj ``And 0 (mkAppN proof xs)))
      let claimType ← inferType claim
      unless claimType.isAppOfArity ``ModuleEntryClosureSpinesRefinesTo 16 do
        throwError "expected the loop call refinement"
      let ready := mkConst (ns ++ `ready)
      let memberReady := mkConst loop.readyName
      let a := claimType.getAppArgs
      let code := mkApp (mkConst ``Closing.Input.code) input
      let (init, writes, d, x) ← initializers code
      let (functions, lookup, bodyReady) ← wrapperBodyReady input ready member memberReady
        (mkConst (inner ++ `inline_closure)) a[15]! g writes
      let v := mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) d
      let (``LetValue.fap, #[_, _, args, _]) := (← Body.kernelWhnf v).getAppFnArgs
        | throwError "expected full application"
      let checked ← mkEqRefl (mkApp (mkConst ``CertiLean.CompCert.V318.Concrete.CheckedProgram.input) a[0]!)
      let top ← Module.generatedCalleeE true member memberReady a[0]! a[1]!
      let sameBase ← mkEqRefl (← mkAppM ``CertiLean.CompCert.V318.Concrete.Runtime.GeneratedCallee.baseContext #[top])
      -- Reuse the checked runtime and ownership policy, replacing the four
      -- loop-specific declaration arguments by the two checked inputs.
      let rule := if writes == 0 then mkConst ``Closing.Input.LineCalleeReady.closureWrapper
        else mkApp (mkConst ``Closing.Input.LineCalleeReady.scalarWrapper) init
      let applied := mkAppN rule
        (#[input, member, ready, memberReady] ++ a.extract 0 4 ++ a.extract 8 16 ++
          #[claim, checked, functions, lookup, bodyReady, d, args, x, ← mkEqRefl code,
            ← mkEqRefl v, sameBase, pointers])
      let theoremValue ← mkLambdaFVars xs applied
      discard <| hooks.addTheorem (ns ++ `refines) (← inferType theoremValue) theoremValue
        "The emitted wrapper calls its checked loop with the forwarded arguments."
  let mark ← Mark.now
  let axioms ← auditedAxioms (← names.get).toList
  let audit ← StepCost.since mark "audit" []
  return {
    fragment := "counted", refines := ns ++ `refines, returns? := none,
    totalReason? := some "The forwarded arguments must satisfy the closure loop entry conditions.",
    axioms, kernelHeartbeats := ← beats.get, nodes,
    costs := (← spent.get).2.push audit }

end CertiLean.Tactic.Certify.Forward

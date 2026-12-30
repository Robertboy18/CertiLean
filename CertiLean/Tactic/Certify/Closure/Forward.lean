/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.ForwardArguments
public import CertiLean.EndToEnd.Closing.ForwardingSite
public import CertiLean.Tactic.Certify.Assumed
public import CertiLean.Tactic.Certify.Closure.Result
public import CertiLean.Tactic.Certify.Verdict

/-!
# The forwarding route of `certify`

A wrapper `f` whose body binds scalar constructors, then calls a recorded helper `target` (a `.fap`
let value) and returns the result, packs it in constructors that it returns, or, after exactly
one scalar binding, branches on it (`forwardingTarget?`). `candidate?` takes the helper when its
body has the counted tails shape and is recursive or a case split after a straight-line prefix of
projections, increments and releases; `Tactic.Certify.Declaration` tries the route when the other
routes leave a residual goal. `build` checks the evaluation at `Config.lp64InlineClosure` with the
wrapper and the helper as members, certifies the helper by the counted tails route
(`Counted.certifyTails`) and proves `f.certified.refines`, that the emitted wrapper refines its
LCNF by calling the helper: by `Closing.Input.LineCalleeReady.closureWrapper`, `scalarWrapper` or
`wrapperThen` after the emitted-body validator (`BodyModule.validate_sound`) when the call is
followed by a return or constructors, and by `caseProof` when it is followed by a branch. When the
count bound of the room reduces, it also adds `f.certified.refines_reached` (the forwarded
arguments and the caller frame as roots of the reached heap) and, when the wrapper's parameter
check reduces to `true`, `f.certified.refines_trees`. Beside `refines_reached` it adds
`f.certified.refines_reached_assumed`, the same claim under the assumption `ArgumentsRepresent` on
the arguments, when a parameter passed as an object has a constructor type (`addAssumedClaim`),
once the verdict is complete and audited, with its own audit; when that claim fails, the verdict
stands without it, and its cost names the reason.
The verdict has no total. `buildSite` proves
`f.certified.forward` for the caller alone, with the helper's refinement as a premise
(`Closing.Input.LineCalleeReady.forwardingSite`, used by `Tactic.Certify.forwardingSite`).
-/

public meta section

namespace CertiLean.Tactic.Certify
open Lean Meta Elab
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd

/-- The same checked call table supports a validated forwarding body and an
owned continuation. Delay whole-body validation until the route is known. -/
private structure WrapperContext where
  functions : Expr
  lookup : Expr
  profile : Expr
  table : Expr
  program : Expr
  runtime : Expr
  ids : Expr
  globals : Expr
  validate : Nat → Nat → MetaM Expr

/-- Validate one forwarding call and its continuation. Only the target belongs to the
closed module, so its call index is zero. The wrapper uses the same header and
closure runtime as the target. The validator checks the emitted call and return. -/
private def wrapperContext (input ready member inlineProof applyClosure : Expr) (name : Name)
    : MetaM WrapperContext := do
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
  let nodup ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none, certificate]
  let targets ← Module.inputTargets #[(name, member)] functions nodup
  let table := mkApp3 (mkConst ``BodyModule.ofTargets) program functions
    (← mkListLit (mkApp2 (mkConst ``CallTarget) program functions) (targets program))
  let top ← Module.generatedCalleeE true input ready program runtime
  let validate (writes packs : Nat) : MetaM Expr := do
    let code := mkApp (mkConst ``Closing.Input.code) input
    let witness ← Body.witnessExpr (Nat.repeat .value writes (.call 0 (Nat.repeat .value packs .leaf)))
    let valid ← mkAppM ``BodyModule.validate #[profile, table, declarations, top, witness, code]
    let type ← mkAppM ``CalleeBodyReady
      #[certificate, program, runtime, ids, declarations, prim, functions, top, code]
    let goal ← mkFreshExprMVar type
    Body.applyWith goal.mvarId! ``BodyModule.validate_sound
      #[← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (← mkEq valid (mkConst ``Bool.true))]
    instantiateMVars goal
  return ⟨functions, Module.lookupInput member, profile, table, program, runtime, ids, globals, validate⟩
end CertiLean.Tactic.Certify

namespace CertiLean.Tactic.Certify.Forward
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd

/-- A caller can package the loop result with other fields. The emitted-body
validator checks the allocation and setters of each such constructor. -/
private partial def packsResult (x : FVarId) : Code .impure → Bool
  | .return y => x == y
  | .let d k =>
    match d.value with
    | .ctor _ args => args.any (fun a => match a with
        | .fvar y => x == y
        | _ => false) && packsResult d.fvarId k
    | _ => false
  | _ => false

/-- Recover a proof that every binding after the call is a constructor and
count the value witnesses required by the validator. -/
private partial def packed (suffix : Expr) : MetaM (Expr × Nat × Expr) := do
  match (← Body.kernelWhnf suffix).getAppFnArgs with
  | (``Code.return, #[_, x]) => return (mkApp (mkConst ``NoFurtherCalls.ret) x, 0, x)
  | (``Code.let, #[_, d, k]) =>
    let v := mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) d
    let (``LetValue.ctor, #[_, info, args, _]) := (← Body.kernelWhnf v).getAppFnArgs
      | throwError "expected a constructor after the forwarding call"
    let (tail, n, x) ← packed k
    return (mkAppN (mkConst ``NoFurtherCalls.pack)
      #[d, info, args, ← mkEqRefl v, k, tail], n + 1, x)
  | _ => throwError "expected a return or constructor after the forwarding call"

/-- Skip only scalar constructor bindings. The emitted-body validator later checks
each binding, including the tag bound and object type. -/
private partial def forwardingTarget? (writes : Nat) : Code .impure → Option Name
  | .let d rest => do
    match d.value with
    | .ctor info _ => guard info.isScalar; forwardingTarget? (writes + 1) rest
    | .fap target _ =>
      if let .cases cs := rest then
        guard (writes == 1 && cs.discr == d.fvarId)
      else guard (packsResult d.fvarId rest)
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
  return (mkConst ``ForwardScalars.done, 0, d, next)

/-- Screen recordings before evaluating the inline header. Only a direct call
with a supported use of its result can use the singleton call table. -/
private def forwarding? (f : Name) (recording : Recording) : Option (Name × Nat × Code .impure) := do
  let outer ← recording.localDeclarations.find? (·.name == f)
  let .code code := outer.value | none
  let target ← forwardingTarget? 0 code
  guard (target != f)
  let inner ← recording.localDeclarations.find? (·.name == target)
  let .code body := inner.value | none
  return (target, code.size, body)

/-- A straight-line ownership prefix can prepare a closure before the first case
split. The tails proof checks each projection, increment and release, and verifies
that the discriminant is a live parameter of the helper. -/
private def casesAfterOwnership : Code .impure → Bool
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ => casesAfterOwnership k
  | .let d k => (d.value matches .oproj ..) && casesAfterOwnership k
  | .cases .. => true
  | _ => false

/-- The complete route also requires a supported proof for the selected helper. -/
def candidate? (f : Name) (recording : Recording) : Option (Name × Nat) := do
  let (target, size, body) ← forwarding? f recording
  -- In addition to loops, check a case analysis with closure calls
  -- in its arms. The proof below checks the parameter tags and all arms.
  let some (true, recursive) := Counted.tailsShape target body | none
  guard (recursive || casesAfterOwnership body)
  return (target, size)

/-- Derive the tree claim from the checked reached theorem.
The accumulator wrapper's entry room is the room of the loop claim; its actual binders are read
back before instantiating the layout rule. -/
private def addRootClaims (hooks : Module.Hooks) (ns rule : Name) : TermElabM Unit := do
  let principal := ns ++ `refines_reached
  let reached := mkConst principal
  forallTelescope (← inferType reached) fun xs _ => do
    let trees ← mkAppM rule #[mkAppN reached xs]
    let .forallE _ signature _ _ ← inferType trees
      | throwError "expected the wrapper parameter check"
    let some (_, check, _) := signature.eq?
      | throwError "expected an equality for the wrapper parameters"
    let yes := mkConst ``Bool.true
    if ← kernelEqual (ns ++ `refines_trees) check yes then
      let proof ← mkLambdaFVars xs (mkApp trees (← mkEqRefl yes))
      discard <| hooks.addTheorem (ns ++ `refines_trees) (← inferType proof) proof
        "Check the recursive fields on the caller's trees before allocating or forwarding them."

/-- The claim `ns.refines_reached` under the assumption that the arguments represent Lean values
of the parameter types or its premise, as `ns.refines_reached_assumed`, by `rule`
(`ClosureWrapperRootsRefines.assumed`, `AccumulatorWrapperRootsRefines.assumed`), which gives the
claim again (`of_assumed`). A parameter of the wrapper `f` among `params` whose impure type is
represented as `lean_object *` (`EmitC.Direct.isObjectType`) and whose domain in the LCNF mono type
of `f` is a `Counted.constructorType` has the type of its inductive type in the type table
`ns.table` (`ContractShaped.addTable?`), every other one the type `any`: the compiler passes a
value of an enumeration such as `Bool` or `Ordering` as an unboxed `uint8_t`, which no type of a
table holds. The kernel evaluates the two checks of `rule`: distinct parameter names with bounded
scalar writes, and types that cover the spines pulled back to the parameters
(`TypeTable.SpinesCovered`). Nothing is added when no parameter has a constructor type, a type has
no layout or a check fails. -/
private def addAssumedClaim (hooks : Module.Hooks) (f ns rule : Name)
    (params : Array (Param .impure)) : TermElabM Unit := do
  let some type ← Counted.monoType? f | return
  let mut typed : Array (Option Name) := #[]
  for param in params, index in [0:params.size] do
    let domain? := Counted.paramDomain? type param.binderName (some (index, params.size))
    let constructor ← match domain? with
      | some domain =>
          if EmitC.Direct.isObjectType param.type then Counted.constructorType domain
          else pure false
      | none => pure false
    typed := typed.push (if constructor then domain?.bind (·.getAppFn.constName?) else none)
  let typeNames := (typed.toList.filterMap id).eraseDups
  if typeNames.isEmpty then return
  let some (tableValue, _) ← ContractShaped.tableE typeNames | return
  let typesE ← mkListLit (mkConst ``Simulation.Concrete.Heap.ArgumentType) (typed.toList.map fun
    | some typeName => mkApp (mkConst ``Simulation.Concrete.Heap.ArgumentType.object)
        (mkNatLit (typeNames.idxOf typeName))
    | none => mkConst ``Simulation.Concrete.Heap.ArgumentType.any)
  let reached := mkConst (ns ++ `refines_reached)
  let reachedType ← inferType reached
  -- The claim at the table `table`, with the two checks of `rule` closed by `Eq.refl`; `none`
  -- when the kernel does not evaluate one of them to `true`.
  let claim? (table : Expr) : TermElabM (Option Expr) :=
    forallTelescope reachedType fun xs _ => do
      let mut proof ← mkAppM rule #[mkAppN reached xs, table, typesE]
      for _ in [0:2] do
        let .forallE _ condition _ _ ← whnf (← inferType proof) | return none
        let some (_, check, yes) := condition.eq? | return none
        unless ← kernelEqual (ns ++ `refines_reached_assumed) check yes do return none
        proof := mkApp proof (← mkEqRefl yes)
      return some (← mkLambdaFVars xs proof)
  if (← claim? tableValue).isNone then return
  let some (tableName, _) ← ContractShaped.addTable? hooks f ns typeNames | return
  let some value ← claim? (mkConst tableName) | return
  Assumed.mark ns
  discard <| hooks.addTheorem (ns ++ `refines_reached_assumed) (← inferType value) value
    s!"The claim `{ns ++ `refines_reached}` under the assumption that the arguments represent Lean \
      values of the parameter types (`Simulation.Concrete.Heap.ArgumentsRepresent`, a stated \
      assumption) at the types {typed.toList.map fun t => (t.map toString).getD "any"} of \
      `{tableName}`, or under its premise that the forwarded values are spine values, by `{rule}`: \
      the types cover the spines pulled back to the parameters (`TypeTable.SpinesCovered`), and \
      this claim gives `{ns ++ `refines_reached}` again (`of_assumed`)."

/-- The certificates of `f`, the definition at the first index of `members` in `e`, its evaluation
at the inline-closure header, for a route with a verdict of its own: the kernel's evaluation
(`checkEvaluation`), the input of `f` with its program, function, declaration and code, and then
`finish`, in the phase `phase`, over the module of the definitions `members`. The result has the
axioms of the theorems with the kernel's heartbeats and the costs. `finish` gets the hooks that add
the declarations, the context of the module, the input of `f` and `optional step`, which defers the
optional work `action` until the verdict is complete and audited: it then runs, outside the local
context of `finish`, with the claims it adds audited alone (`Assumed.audited`), and every error of it
but an interrupt restores the environment and the costs so far, and is the reason of the step
`step`. With `words` the inputs of the route are in the program of the C file and
`lean_uint64_to_nat` (`Module.Context.words?`). -/
def checkMembers (f ns : Name) (phase : String) (e : Evaluation) (members : List Nat)
    (finish : Module.Hooks → (String → TermElabM Unit → TermElabM Unit) → Module.Context → Expr →
      TermElabM Unit) (words : Bool := false) :
    DecisionM (Array Name × Array (String × Nat) × Array StepCost) := do
  let some i := members.head? | reject "S (selection)" s!"no definition of {f}"
  let spent ← IO.mkRef (0, #[])
  let (evaluation, filtered, bits, bitsEq, initial) ← checkEvaluation spent f ns true (.ok e)
  if filtered then reject "S (selection)" "filtered program"
  let ctx : Module.Context :=
    { f, evaluation, members, recordE := mkConst (ns ++ `record),
      evaluationE := mkConst (ns ++ `evaluation), validE := mkConst (ns ++ `valid),
      checksE := mkConst (ns ++ `checks), evaluationBits := bits, evaluationBitsEq := bitsEq }
  let beats ← IO.mkRef initial
  let names ← IO.mkRef (#[] : Array Name)
  let deferred ← IO.mkRef (#[] : Array (String × TermElabM Unit))
  inPhase phase <| withOptions (maxRecDepth.set · recordingRecDepth) do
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
    let optional (step : String) (action : TermElabM Unit) : TermElabM Unit :=
      deferred.modify (·.push (step, action))
    let ctx ← if words then do
        let check (evaluation : Expr) := mkApp (mkConst ``Closing.wordsCheck) evaluation
        let (strings, stringNames) := Quote.numbersProof (evaluation.lowered.stringGlobals.map Prod.fst)
        let (numbers, names) := Quote.numbersProof (evaluation.lowered.definitions.map Prod.fst)
        discard <| hooks.addTheorem (ns ++ `words)
          (← mkEq (check ctx.evaluationE) (mkConst ``Bool.true))
          (mkAppN (mkConst ``Closing.wordsCheck_of_numbers)
            #[ctx.evaluationE, strings, numbers, stringNames, names, RunCheck.trueRefl])
          s!"The C file of the recording of `{f}` has nothing else at the names of \
            `lean_uint64_to_nat` and `lean_big_uint64_to_nat` of `lean.h` (`Closing.wordEntries`)."
        pure { ctx with words? := some (mkConst (ns ++ `words)) }
      else pure ctx
    hooks.addDefinition (ns ++ `input) (mkConst ``Closing.Input) (← ctx.routeInput i)
      s!"Checked entry of {f}."
    let input := mkConst (ns ++ `input)
    for (suffix, proj) in [(`program, ``Closing.Input.program), (`function, ``Closing.Input.function),
        (`declaration, ``Closing.Input.declaration), (`code, ``Closing.Input.code)] do
      let value := mkApp (mkConst proj) input
      hooks.addDefinition (ns ++ suffix) (← inferType value) value s!"Checked {suffix} of {f}."
    finish hooks optional ctx input
  let mark ← Mark.now
  let mut axioms ← auditedAxioms (← names.get).toList
  let audit ← StepCost.since mark "audit" []
  spent.modify fun (nodes, costs) => (nodes, costs.push audit)
  for (step, action) in ← deferred.get do
    let (costs, added, kernel) := (← spent.get, ← names.get, ← beats.get)
    let mark ← Mark.now
    let claims : TermElabM (List Name × Unit) := do
      withOptions (maxRecDepth.set · recordingRecDepth) action
      -- An attempt inside the step that failed has taken its theorems back.
      let env ← getEnv
      return (((← names.get).extract added.size).toList.filter env.contains, ())
    -- The principal certificate has already passed its audit. Charge each
    -- additional proof and its audit to the step recorded below. A shared
    -- limit, including that of a publication retry, still bounds all steps.
    match ← withFreshHeartbeats (Assumed.audited claims) with
    | .ok (_, used) =>
      axioms := axioms ++ used.filter (!axioms.contains ·)
      -- The hooks pushed the checks of the theorems; the rest is the elaboration and the audit.
      let whole ← StepCost.since mark (step ++ StepCost.addedMark) []
      let checks := StepCost.total ((← spent.get).2.extract costs.2.size)
      let rest := { whole with
        milliseconds := whole.milliseconds - checks.milliseconds
        heartbeats := whole.heartbeats - checks.heartbeats }
      spent.modify fun (nodes, costs) => (nodes, costs.push rest)
    | .error reason =>
      spent.set costs; names.set added; beats.set kernel
      let cost ← StepCost.since mark (step ++ StepCost.notAddedMark ++ reason) []
      spent.modify fun (nodes, costs) => (nodes, costs.push cost)
  return (axioms, ← beats.get, (← spent.get).2)

/-- The two paths share the checked program, caller and helper inputs (`checkMembers`).
Only the full path can construct a `Certified` result. `finish` also gets the context of the helper
`target`, the input of the caller `f` and the body of the helper. -/
private def checkWith (f target ns : Name) (e : Evaluation)
    (finish : Module.Hooks → (String → TermElabM Unit → TermElabM Unit) → Module.Context →
      Counted.Context → Expr → Code .impure → TermElabM Unit) :
    DecisionM (Array Name × Array (String × Nat) × Array StepCost) := do
  let some i := e.definitions.findIdx? (·.declaration.name == f)
    | reject "S (selection)" s!"missing wrapper {f}"
  let some j := e.definitions.findIdx? (·.declaration.name == target)
    | reject "S (selection)" s!"missing helper {target}"
  checkMembers f ns "G (forward)" e [i, j] fun hooks optional ctx input => do
    discard <| Module.addLineReady hooks ctx f (ns ++ `ready) input
    let (g, inner, member) ← Module.addMemberInput hooks ctx true j
    let loop : Counted.Context :=
      { f := g, line := true, header := true, inputE := member,
        paramsE := mkApp (mkConst ``Closing.Input.declaration) member,
        programE := mkApp (mkConst ``Closing.Input.program) member,
        functionE := mkApp (mkConst ``Closing.Input.function) member,
        codeE := mkApp (mkConst ``Closing.Input.code) member,
        readyName := inner ++ `ready, bodyReadyName := inner ++ `body_ready,
        refinesName := inner ++ `refines }
    let some helper := ctx.evaluation.definitions[j]? | throwError "missing helper"
    let .code body := helper.declaration.value
      | throwError "expected a helper body"
    finish hooks optional ctx loop input body

/-- Check the caller against a named helper, leaving the helper refinement as
a theorem argument. No refinement verdict is returned by this operation. -/
def buildSite (f ns : Name) (recording : Recording) : DecisionM (Name × Array Name) := do
  let some (target, _, _) := forwarding? f recording
    | reject "S (selection)" "expected a forwarding call to a recorded helper"
  let .ok e := evaluate Config.lp64InlineClosure recording
    | reject "K (kernel evaluation)" "could not evaluate the inline closure program"
  let (axioms, _, _) ← checkWith f target ns e fun hooks _ _ loop input _ => do
    let (inlineName, _) ← Counted.addInlineClosure hooks loop
    let member := loop.inputE
    let ready := mkConst (ns ++ `ready)
    let code := mkApp (mkConst ``Closing.Input.code) input
    let (init, writes, d, suffix) ← initializers code
    let (free, packs, _) ← packed suffix
    let v := mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) d
    let (``LetValue.fap, #[_, _, args, _]) := (← Body.kernelWhnf v).getAppFnArgs
      | throwError "expected a forwarding call"
    let val := mkConst ``CertiLean.Runtime.Value
    let st := mkConst ``CertiLean.Runtime.State
    let appTy ← mkArrow val (← mkArrow (mkApp (mkConst ``List [0]) val)
      (← mkArrow st (← mkArrow st (← mkArrow val (mkSort 0)))))
    let proof ← withLocalDeclD `applyClosure appTy fun apps => do
      let wrapper ← wrapperContext input ready member (mkConst inlineName) apps loop.f
      let body ← mkLambdaFVars #[apps] (← wrapper.validate writes packs)
      let mut proof := mkAppN (mkConst ``Closing.Input.LineCalleeReady.forwardingSite)
        #[init, input, member, ready, wrapper.program, wrapper.runtime, wrapper.ids, wrapper.globals,
          wrapper.functions, d, args, suffix, free, body]
      -- The program, target lookup, definition, extern exclusion, arity,
      -- caller body and call operands are all checked by kernel reduction.
      for _ in [:7] do
        let .forallE _ t _ _ ← inferType proof | throwError "expected a forwarding condition"
        let some (_, _, rhs) := t.eq? | throwError "expected a forwarding equality"
        proof := mkApp proof (← mkEqRefl rhs)
      instantiateMVars proof
    discard <| hooks.addTheorem (ns ++ `forward) (← inferType proof) proof
      "The caller refines its emitted code whenever its helper satisfies the stated contract."
  return (ns ++ `forward, axioms)

/-- Check the wrapper and its helper using one recording and one checked evaluation. -/
def build (f target : Name) (e : Evaluation) (nodes : Nat) : DecisionM Certified := do
  let ns := certileanNamespace (← getEnv) f
  let (axioms, kernelHeartbeats, costs) ← checkWith f target ns e fun hooks optional ctx loop input body => do
    let g := loop.f
    let member := loop.inputE
    let params := ((ctx.evaluation.definitions.find? (·.declaration.name == f)).map
      (·.declaration.params)).getD #[]
    let inner := loop.refinesName.modifyBase Name.getPrefix
    discard <| Module.addLineReady hooks ctx g loop.readyName member
    discard <| Counted.certifyTails hooks loop (Counted.takesTails g body)
    let proof := mkConst loop.refinesName
    forallTelescope (← inferType proof) fun xs conclusion => do
      -- The roots theorem bundles the call refinement with the entry conditions.
      -- Optional restart and result-shape premises follow the code pointers.
      let some pointers := xs[8]?
        | throwError "unexpected closure helper premises"
      unless conclusion.isAppOfArity ``ModuleEntryClosureSpinesRootsRefines 16 do
        throwError "expected a closure helper with spine roots"
      let claim := mkProj ``And 1 (mkProj ``And 0 (mkProj ``And 0 (mkAppN proof xs)))
      let claimType ← inferType claim
      unless claimType.isAppOfArity ``ModuleEntryClosureSpinesRefinesTo 16 do
        throwError "expected the helper call refinement"
      let ready := mkConst (ns ++ `ready)
      let memberReady := mkConst loop.readyName
      let a := claimType.getAppArgs
      let code := mkApp (mkConst ``Closing.Input.code) input
      let (init, writes, d, suffix) ← initializers code
      let inlineProof := mkConst (inner ++ `inline_closure)
      let wrapper ← wrapperContext input ready member inlineProof a[15]! g
      let v := mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) d
      let (``LetValue.fap, #[_, _, args, _]) := (← Body.kernelWhnf v).getAppFnArgs
        | throwError "expected full application"
      let checked ← mkEqRefl (mkApp (mkConst ``CertiLean.CompCert.V318.Concrete.CheckedProgram.input) a[0]!)
      let top ← Module.generatedCalleeE true member memberReady a[0]! a[1]!
      let sameBase ← mkEqRefl
        (← mkAppM ``CertiLean.CompCert.V318.Concrete.Runtime.JoinedCallee.baseContext
          #[← Body.joinedCallee top])
      -- Reuse the checked runtime and ownership policy, replacing the four
      -- loop-specific declaration arguments by the two checked inputs.
      let common := #[input, member, ready, memberReady] ++ a.extract 0 4 ++ a.extract 8 16 ++
        #[claim, checked, wrapper.functions, wrapper.lookup]
      let branches := (← Body.kernelWhnf suffix).isAppOf ``Code.cases
      let theoremValue ← if branches then
        let built := mkApp2 (mkConst ``Closing.Input.inlineHeader_build_eq) member inlineProof
        caseProof common wrapper.profile wrapper.table init d args suffix (← mkEqRefl code)
          (← mkEqRefl v) sameBase pointers built xs
      else do
        let (free, packs, x) ← packed suffix
        let bodyReady ← wrapper.validate writes packs
        let tail := if packs == 0 then #[x] else #[suffix, free]
        let rule := if packs > 0 then mkApp (mkConst ``Closing.Input.LineCalleeReady.wrapperThen) init
          else if writes == 0 then mkConst ``Closing.Input.LineCalleeReady.closureWrapper
          else mkApp (mkConst ``Closing.Input.LineCalleeReady.scalarWrapper) init
        mkLambdaFVars xs (mkAppN rule (common ++ #[bodyReady, d, args] ++ tail ++
          #[← mkEqRefl code, ← mkEqRefl v, sameBase, pointers]))
      discard <| hooks.addTheorem (ns ++ `refines) (← inferType theoremValue) theoremValue
        "The emitted wrapper calls its checked helper with the forwarded arguments."
      if branches then
        if let some reached ← accumulatorRoots? (mkConst (ns ++ `refines)) then
          discard <| hooks.addTheorem (ns ++ `refines_reached) (← inferType reached) reached
            "The forwarded arguments and caller frame are roots of the reached heap."
          addRootClaims hooks ns ``AccumulatorWrapperRootsRefines.onTrees
          optional "refines_reached_assumed" <|
            addAssumedClaim hooks f ns ``AccumulatorWrapperRootsRefines.assumed params
      -- Reuse the accepted theorem so the kernel never rechecks the loop proof.
      -- The room index comes from the loop's ModuleEntryClosureSpinesRefinesTo.
      else if let some fits := Counted.roomFits? a[13]? then
        let roots := if writes == 0 && (← Body.kernelWhnf suffix).isAppOf ``Code.return then ``ClosureWrapperRefines.roots
          else ``ScalarWrapperRefines.roots
        let wrapper := mkAppN (mkConst (ns ++ `refines)) xs
        let arity ← mkEqRefl (← mkAppM ``Array.size #[args])
        let reached ← mkAppM roots #[wrapper, fits, arity]
        let value ← mkLambdaFVars xs reached
        discard <| hooks.addTheorem (ns ++ `refines_reached) (← inferType value) value
          "Ownership and count bounds follow from the forwarded roots and reached heap."
        addRootClaims hooks ns ``ClosureWrapperRootsRefines.onTrees
        optional "refines_reached_assumed" <|
          addAssumedClaim hooks f ns ``ClosureWrapperRootsRefines.assumed params
  return {
    fragment := "counted", refines := ns ++ `refines, returns? := none,
    totalReason? := some "The loop requires entry conditions on forwarded values and any retained caller roots.",
    axioms, kernelHeartbeats, nodes, costs }

end CertiLean.Tactic.Certify.Forward

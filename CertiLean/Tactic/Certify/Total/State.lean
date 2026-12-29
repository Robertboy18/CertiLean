/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Claim.State
public import CertiLean.Tactic.Certify.Counted.Total
public import CertiLean.Tactic.Certify.ObjectIndexRoute
import all CertiLean.Tactic.Certify.Counted.Total

/-!
# Total correctness of state actions with an immediate result

Use the existing callee refinement, including its void parameters. The
readback proof checks both the immediate result of the declaration and the
source equation for the final token. Calls to opaque state primitives do
not acquire equations by this route.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Input

open Lean Lean.Compiler.LCNF CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.Source CertiLean.Source.Claim

/-- The LCNF action has one more argument than its C entry. The proof of
`projected` checks exactly which parameter the emitter omits. -/
def stateArguments (args : List Immediate) : List CertiLean.Runtime.Value :=
  args.map Immediate.source ++ [.tagged 0]

/-- A certificate for the full result of an ST action with an immediate value.
Every check is an equation on the recorded declaration or an argument
representation, including preservation of the supplied source token. -/
theorem immediateState {A B σ : Type} (input : Closing.Input) (action : A → ST σ B)
    (args : A → List Immediate) (out : ImmediateOutput B)
    (others : List (Decl .impure))
    (refines : ModuleCallRefines input.program (input.declaration :: others)
      input.function input.declaration input.code)
    (value : input.declaration.value = .code input.code)
    (joins : bodiesScopedCheck (input.declaration :: others) = true)
    (names : List String)
    (closed : namesClosedCheck input.program (wordToNatFunctions.map Prod.fst) names = true)
    (defined : DefinedAs input.program wordToNatFunctions)
    (named : NamedFunctions input.program names input.function)
    (fits : ∀ a, ∀ x ∈ args a, x.Fits)
    (typed : ∀ a, ParametersTyped input.declaration.params.toList (stateArguments (args a)))
    (projected : ∀ a, nonvoidEntries input.declaration.params.toList (stateArguments (args a)) =
      (args a).map Immediate.source)
    (casted : ∀ a, immediatesCheck (args a) input.declaration.params.toList.dropLast
      input.function.parameters = true)
    (s : ST.Internal.Void σ)
    (readback : ∀ a, (action a s).state = s ∧
      (Readback.declDenote
        (Readback.closedSummaries (input.declaration :: others) (closeCallsSummaries (input.declaration :: others))
          Model.enter Model.leave (others.length + 1))
        Model.enter Model.leave input.declaration (stateArguments (args a)) CertiLean.Runtime.State.empty
      ).map Prod.snd = some (out.result (action a s).val))
    (runtime : Interface) :
    TotalCorrect (clightSystem input.program runtime input.function)
      (clightCallInputs input.program runtime fun a => (args a).map Immediate.clight)
      ((clightValueOutputs input.program runtime out.holds out.unique).stOut s)
      (fun a => action a s) := by
  apply TotalCorrect.stOut (action := action) (initial := s) _ (fun a => (readback a).1)
  exact totalCorrect_of_entries (base := dispatcher input.program) (ids := dispatcherIds)
    (P := (input.declaration :: others)) (declaration := input.declaration) (code := input.code)
    refines (List.mem_cons_self) value joins (input.callsInternally_of_names closed defined named)
    typed (fun a alloc => by rw [projected]; exact argumentsRelation_immediates alloc _ (fits a))
    (fun a m => (of_immediatesCheck (casted a)).2 _ _ m) out
    (fun a => ⟨_, (readback a).2⟩) runtime

end CertiLean.EndToEnd.Closing.Input

end

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta Lean.Compiler.LCNF CertiLean.EndToEnd

/-- Build the immediate arguments and the Lean application from the same
tuple. Erased type arguments remain quantified in the statement. -/
private def stateProof? (fn : Expr) (sig : ParameterSignature) (world payload : Expr)
    (slots : List Bool) (programE functionE inputE refinesE : Expr) (headers : List String)
    (token : Expr) : Elab.TermElabM (Option TotalStatement) := do
  if (LeanScalar.intParameter? sig.scalars).isSome then return none
  let kinds := sig.scalars.toList
  let leaves := (kinds.filterMap LeanScalar.cases?).foldl (fun n row => n * row.2.length) 1
  if leaves > 64 then return none
  let (out, output) ← match ← sig.scalarSignature? with
    | .ok scalar => pure (mkApp3 (mkConst ``Source.Claim.ImmediateOutput.scalar) payload
        scalar.res (← scalar.result.injective), TotalRepresentation.scalar)
    | .error _ =>
      if let some unique ← singleValued? payload then
        let index := Expr.lam `b payload (mkNatLit 0) .default
        let inj ← withLocalDeclD `a payload fun a => withLocalDeclD `b payload fun b => do
          withLocalDeclD `h (← mkEq (mkNatLit 0) (mkNatLit 0)) fun h =>
            mkLambdaFVars #[a, b, h] (mkApp2 unique a b)
        pure (mkApp3 (mkConst ``Source.Claim.ImmediateOutput.tagged) payload index inj, .single)
      else
        let some (index, injective) ← numberOf? payload | return none
        pure (mkApp3 (mkConst ``Source.Claim.ImmediateOutput.tagged) payload index injective, .taggedNat)
  let parts (a : Expr) : MetaM (Array Expr) :=
    if kinds.isEmpty then pure #[] else Tactic.Header.tupleComponents a kinds.length
  let (action, args, fits) ← withLocalDeclD `a sig.inputType fun a => do
    let some (_, words) := (sig.enc.beta #[a]).listLit? | throwError "expected scalar arguments"
    let (args, fits) := immediates slots words
    let values := ((← parts a).toList.zip kinds).map fun (x, k) => k.value x
    return (← mkLambdaFVars #[a] (fn.beta values.toArray), ← mkLambdaFVars #[a] args,
      ← mkLambdaFVars #[a] fits)
  let yes ← mkEqRefl (mkConst ``Bool.true)
  let code ← mkAppM ``DeclValue.code #[mkApp (mkConst ``Closing.Input.code) inputE]
  let claim ← inferType refinesE
  let members ← if claim.isAppOfArity ``CallRefines 4 then pure [] else do
    let declarations := claim.getAppArgs[1]!
    unless declarations.isAppOfArity ``List.map 4 do return none
    let some (_, _ :: others) := declarations.appArg!.listLit? | return none
    pure others
  let others ← mkListLit (← inferType (mkApp (mkConst ``Closing.Input.declaration) inputE))
    (members.map (mkApp (mkConst ``Closing.Input.declaration)))
  let cnames := (inputE :: members).map fun member =>
    mkApp (mkConst ``EmitC.Surface.FunctionDefinition.name)
      (mkApp (mkConst ``Closing.Input.definition) member)
  let names ← mkListLit (mkConst ``String) (cnames ++ headers.map mkStrLit)
  let .ok named ← firstNamedFunction? names
    (mkApp3 (mkConst ``Source.Claim.NamedFunctions) programE names functionE) | return none
  let defined ← definedAsProof (mkApp2 (mkConst ``DefinedAs) programE (mkConst ``wordToNatFunctions))
  let head := mkAppN (mkConst ``Closing.Input.immediateState)
    #[sig.inputType, payload, world, inputE, action, args, out, others, refinesE,
      ← mkEqRefl code, yes, names, yes, defined, named, fits]
  -- The final placeholder is the void state argument. Earlier erased slots
  -- have a C word, as required by the ordinary immediate argument rule.
  let .forallE _ domain _ _ ← inferType head | return none
  let mut typed ← `(.cons (.tagged _ _ rfl) .nil)
  for erased in slots.reverse do
    let arg ← if erased then `(.tagged _ _ rfl) else `(.scalar _)
    typed ← `(.cons $arg $typed)
  let typedE ← moduleTotalTheorem?.elabProof (← `(fun _ => $typed)) (← Core.betaReduce domain)
  let .forallE _ (.forallE _ _ projected _) _ _ ← inferType (mkApp head typedE) | return none
  let kept ← withLocalDeclD `a sig.inputType fun a =>
    do mkLambdaFVars #[a] (← reflLeaf (projected.instantiate1 a))
  let ready := mkApp4 head typedE kept (.lam `a sig.inputType yes .default) token
  let .forallE _ (.forallE _ _ goal _) _ _ ← inferType ready | return none
  -- Split finite parameters once for both equations. A leaf is accepted
  -- only when the kernel checks its token equation and its value equation.
  let leaf (p : Expr) : MetaM Expr := do
    let_expr And state result := p | throwError "expected state and value equations"
    return mkApp4 (mkConst ``And.intro) state result (← reflLeaf state) (← reflLeaf result)
  let binders := kinds.mapIdx fun i k =>
    (Name.mkSimple s!"x{i}", fun (_ : Array Expr) => (pure k.leanType : Elab.TermElabM Expr))
  let readback ← withLocalDeclsD binders.toArray fun xs => do
    let p ← Core.betaReduce (goal.instantiate1 (← tupleOf xs.toList))
    let splits := (xs.toList.zip kinds).filterMap fun (x, k) =>
      k.cases?.map fun (casesOn, ctors) => (x, casesOn, ctors)
    let proof ← mkLambdaFVars xs (← casesProve leaf p splits)
    withLocalDeclD `a sig.inputType fun a =>
      do mkLambdaFVars #[a] (mkAppN proof (← parts a))
  let value := mkApp ready readback
  let type := (← Core.betaReduce (← inferType value)).replace fun e =>
    if e == mkApp (mkConst ``Closing.Input.program) inputE then some programE
    else if e == mkApp (mkConst ``Closing.Input.function) inputE then some functionE
    else none
  return some { type, value, scope := { runtime := .every, inputs := kinds.map fun _ => .scalar, output } }

/-- Recognize a saturated ST action whose final token is absent from the C
signature. The ordinary parameter checker runs on the value projection, so
the world type may itself be an erased parameter. -/
def stateTotalTheorem? (f : Name) (parameters : List (Param .impure))
    (programE functionE inputE refinesE : Expr) (headers : List String := []) :
    Elab.TermElabM (Option TotalStatement) := do
  unless parameters.getLast?.any (·.type.isVoid) do return none
  let claim ← inferType refinesE
  unless claim.isAppOfArity ``CallRefines 4 || claim.isAppOfArity ``ModuleCallRefines 5 do
    return none
  let answer : Except String (Option TotalStatement) ← withErasedParameters f parameters.dropLast
      fun erased slots fn type kept =>
    forallTelescope type fun xs result => do
      let_expr ST world payload := result | return none
      if xs.any fun x => result.containsFVar x.fvarId! then return none
      withLocalDeclD `s (mkApp (mkConst ``ST.Internal.Void) world) fun token => do
        let out := mkApp (fn.beta xs) token
        let projected ← mkLambdaFVars xs (mkApp3 (mkConst ``ST.Out.val) world payload out)
        let .ok sig ← parameterSignatureOf? projected (← inferType projected) kept | return none
        let some statement ← stateProof? fn sig world payload slots programE functionE inputE
          refinesE headers token | return none
        let binders := erased.push token
        return some { statement with
          type := ← mkForallFVars binders statement.type
          value := ← mkLambdaFVars binders statement.value }
  return answer.toOption.getD none

/-- Try state readback only after the ordinary total routes. Preserve their
diagnostics and claims when the refinement or either equation fails. -/
def stateTotal (spec root : Name) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  if result.total?.isSome then return result
  let some info := (← getEnv).find? spec | return result
  unless info.type.getForallBody.consumeMData.isAppOfArity ``ST 2 do return result
  let some d := recording.internalized.declarations.find? (·.name == root) | return result
  unless d.params.back?.any (·.type.isVoid) do return result
  let ns := spec ++ `certified
  unless (← getEnv).contains (ns ++ `input) do return result
  let build : Elab.TermElabM (Option TotalStatement) :=
    tryFresh
      (stateTotalTheorem? root d.params.toList (mkConst (ns ++ `program))
        (mkConst (ns ++ `function)) (mkConst (ns ++ `input)) (mkConst result.refines))
      fun error => do
        claimFails (ns ++ `total) error
        return none
  let some { type, value, scope } ← build | return result
  withObjectTotal spec result "stateTotal" scope do
    addTheorem (ns ++ `total) type value
      s!"Every call returns the value of `{spec}`. The Lean action returns its token unchanged."

end CertiLean.Tactic.Certify

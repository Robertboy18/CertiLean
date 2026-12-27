/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Tactic.Decide.Link
public meta import Lean.Compiler.Options

public import CertiLean.Contract.ReplayHeap
public import CertiLean.Tactic.Certify.Declaration
public import CertiLean.Tactic.Decide.Link
public import CertiLean.Tactic.Decide.Source

/-!
# The decision function of a goal and a checked run of its C code

For a closed goal `p`, the decision function `g` takes the fixed-width integer literals of `p` as
parameters: `g xs := decide (P xs)` with `P lits` equal to `p` as terms. `certify` gives total correctness
for `g` over every input (`g.certified.total`: the C function computes `g`). The replay checker
proposes a run of that C function on the encoded literals, and the kernel checks the equation
`Replay.checkRounds … = some (f, out b)` by evaluating the Clight program.
`EndToEnd.Replay.decide_eq_of_checkRounds` combines the claim and the run into `decide p = b`, and
`EndToEnd.Replay.of_checkRounds` into `p` when `b` is `true`. `g lits = decide p` holds by unfolding
`g`, so the kernel never evaluates `decide p`.

`runProof` returns a `Failure` when `p` has no literal, `certify` gives `g` no total correctness claim, or
the run fails (stuck, out of rounds, no Boolean result, rejected by the kernel). A run that returns
`false` refutes `p`. `certified_decide` takes this route after the root route, and before it with
`(share := 0)`.
-/

public meta section

namespace CertiLean.Tactic.Decide

open Lean Meta Elab
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.Tactic.Certify

/-- An error for a proposition with universe parameters: a root has none, so it has no C code. -/
def requireMonomorphic (p : Expr) : MetaM Unit := do
  if p.hasLevelParam then
    throwError "certified_decide: the proposition is universe polymorphic:{indentExpr p}"

/-- The auxiliary definition `<decl>.certified_decide_<n> := value`, compiled at once (not
postponed, so that `certify` finds its impure LCNF body) and without closed-term extraction. -/
def addRoot (value : Expr) : MetaM Name := do
  let name ← mkAuxDeclName `certified_decide
  let decl := Declaration.defnDecl {
    name, levelParams := [], type := ← inferType value, value
    hints := .abbrev, safety := .safe }
  try
    withOptions (Elab.async.set · false) do
    withOptions (Compiler.compiler.postponeCompile.set · false) do
    withOptions (Compiler.LCNF.compiler.extract_closed.set · false) do
      addAndCompileSync decl
  catch error =>
    throwError "certified_decide: the root {name} does not compile: {error.toMessageData}"
  return name

/-- The total correctness claim `total` at the runtime interface `EndToEnd.dispatcher` of its program: a
claim stated for every runtime interface is applied to `EndToEnd.dispatcher` of the program; a
claim stated in `GeneratedRuntime base program EndToEnd.dispatcherIds` for every `base` (the
module route) is applied to `Runtime.Interface.empty`, at which that runtime is
`EndToEnd.dispatcher` of the program (`EndToEnd.dispatcher_eq_generatedRuntime`, by `rfl`), and
to `EndToEnd.excludesOn_empty` when it asks for `GeneratedRuntime.ExcludesOn` of the base. Any
other claim is returned unchanged. -/
def atRuntime (total : Expr) : MetaM Expr := do
  let type ← inferType total
  let .forallE _ runtimeType _ _ := type | return total
  unless runtimeType.isConstOf ``CompCert.V318.Concrete.Runtime.Interface do return total
  -- The program and the runtime interface are the first two arguments of `clightSystem` in the
  -- conclusion.
  let system? ← forallTelescope type fun xs body => do
    let some system := body.getAppArgs.find? (·.isAppOfArity ``Source.Claim.clightSystem 3)
      | return none
    let runtime := system.getAppArgs[1]!
    return some (system.getAppArgs[0]!,
      runtime.isAppOfArity ``CompCert.V318.Concrete.Runtime.GeneratedRuntime 3 &&
        runtime.getAppArgs[0]! == xs[0]!)
  let some (program, generated) := system?
    | throwError "certified_decide: unexpected total correctness claim {type}"
  unless generated do return mkApp total (mkApp (mkConst ``EndToEnd.dispatcher) program)
  let atEmpty := mkApp total (mkConst ``CompCert.V318.Concrete.Runtime.Interface.empty)
  if let .forallE _ premise _ _ := (← inferType atEmpty) then
    if premise.isAppOf ``CompCert.V318.Concrete.Runtime.GeneratedRuntime.ExcludesOn then
      return mkApp atEmpty (mkConst ``EndToEnd.excludesOn_empty)
  return atEmpty

/-- The types whose literals become parameters of the decision function. -/
def literalTypes : Array Name :=
  #[``UInt8, ``UInt16, ``UInt32, ``UInt64, ``Int8, ``Int16, ``Int32, ``Int64]

/-- A numeral of a type of `literalTypes`, or its negation. -/
def isLiteral (e : Expr) : Bool :=
  let n := if e.isAppOfArity ``Neg.neg 3 then e.appArg! else e
  n.isAppOfArity ``OfNat.ofNat 3 && (n.getArg! 1).isRawNatLit &&
    (n.getArg! 0).constName?.any literalTypes.contains

/-- The distinct literals of `e`, in order of first occurrence; a negated numeral counts once. -/
partial def literalsOf (e : Expr) : Array Expr :=
  (go e).run #[] |>.2
where
  go (e : Expr) : StateM (Array Expr) Unit := do
    if isLiteral e then
      unless (← get).contains e do modify (·.push e)
      return
    match e with
    | .app f a => do go f; go a
    | .lam _ t b _ | .forallE _ t b _ => do go t; go b
    | .letE _ t v b _ => do go t; go v; go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => pure ()

/-- `fun xs => @decide p inst` with each literal of `lits` replaced by its parameter, when that is
type correct. Applied to `lits` it is `@decide p inst` after beta reduction. -/
def decisionFunction? (p inst : Expr) (lits : Array Expr) : MetaM (Option Expr) := do
  let decision := mkApp2 (mkConst ``Decidable.decide) p inst
  let types ← lits.mapM inferType
  withLocalDeclsDND (types.mapIdx fun i t => (.mkSimple s!"x{i}", t)) fun xs => do
    let body := decision.replace fun e => (lits.findIdx? (· == e)).map (xs[·]!)
    let value ← mkLambdaFVars xs body
    return if ← isTypeCorrect value then some value else none

private unsafe def evalValueUnsafe (e : Expr) : MetaM Concrete.Value :=
  evalExpr Concrete.Value (mkConst ``Concrete.Value) e

/-- The value of a closed Clight value expression, for the interpreter only. -/
@[implemented_by evalValueUnsafe] private opaque evalValue (e : Expr) : MetaM Concrete.Value

private unsafe def evalValuesUnsafe (e : Expr) : MetaM (List Concrete.Value) :=
  evalExpr (List Concrete.Value) (mkApp (mkConst ``List [0]) (mkConst ``Concrete.Value)) e

/-- The value of a closed list of Clight values, for the interpreter only. -/
@[implemented_by evalValuesUnsafe] private opaque evalValues (e : Expr) : MetaM (List Concrete.Value)

/-- The linked program of the recording `ns.record` and the identifier of `f`, recomputed for the
interpreter. The kernel checks the run on the program of the claim. -/
def interpreterProgram (ns f : Name) :
    TermElabM (Except Failure (Concrete.CheckedProgram × Clight.Ident)) := do
  let recording ← evalRecording (ns ++ `record)
  let cfg := Config.lp64With (← Calls.inlineInput (ns ++ `input))
  let .ok e := evaluate cfg recording | return .error (.link "the pipeline evaluation fails")
  let some d := e.definitions.find? (·.declaration.name == f)
    | return .error (.link s!"{f} has no C definition")
  let .ok linked := cfg.linkWord e | return .error (.link "the linker rejects the file")
  return .ok (linked.program, EmitC.LP64ClightContext.sourceIdentifier d.definition.name)

/-- The value of the call of `id` in `p` on `args` after at most `rounds` replay rounds, or the
round with no checked transition and the external function called there, or the rounds spent,
from one run of the interpreter (`Replay.roundsOrStuck`). -/
def replayValue {r : Concrete.Runtime.Interface} (p : Concrete.CheckedProgram)
    (handler : Replay.Handler r) (id : Clight.Ident) (args : List Concrete.Value) (rounds : Nat) :
    Except Failure Concrete.Value :=
  match Replay.entry? p id, Concrete.Global.initialMemory p.input with
  | some f, some m =>
    let q : ClightSemantics.State (Concrete.clightModel p r) := .calling (.internal f) args .stop m
    match Replay.roundsOrStuck handler rounds 0 q with
    | .ok v => .ok v
    | .error (some (i, .calling (.external ef ..) ..)) => .error (.stuck i (some (match ef with
      | .external name _ | .builtin name _ | .runtime name _ => name
      | _ => "of the memory model")))
    | .error (some (i, _)) => .error (.stuck i none)
    | .error none => .error (.fuel rounds)
  | none, _ => .error (.link "the program has no internal function for the identifier")
  | _, none => .error (.link "the program has no initial memory")

/-- A proof of `p` from the total correctness claim of its decision function and a kernel-checked run of
the C function on the literals of `p` (`Replay.of_checkRounds`), or why there is none. `links`
bounds the imported functions linked into the C file, `rounds` the replay rounds and `fuel` the
runtime operations of the heap handler. A run that returns `false` refutes `p` (`refutation`), by
`Replay.decide_eq_of_checkRounds`. -/
def runProof (p inst : Expr) (links rounds fuel : Nat) : TermElabM (Except Failure Expr) := do
  let lits := literalsOf p
  let some last := lits.back? | return .error .noLiterals
  let some value ← decisionFunction? p inst lits | return .error .notAbstractable
  let g ← try addRoot value catch e => return .error (.compile e.toMessageData)
  let (linked, _) ← linkCallees g links
  try
    let certified ← match ← (certifyDeclaration g).run with
      | .ok certified => pure certified
      | .error rejection => return .error (.rejected rejection)
    let some total := certified.total?
      | return .error (.noTotal (certified.totalReason?.getD "no reason given"))
    let claim ← atRuntime (mkConst total)
    let claimType ← inferType claim
    let args := claimType.getAppArgs
    let (some system, some inputs, some outputs) :=
        (args.find? (·.isAppOfArity ``Source.Claim.clightSystem 3),
         args.find? (·.isAppOfArity ``Source.Claim.clightCallInputs 4),
         args.find? (·.isAppOfArity ``Source.Claim.clightOutputs 5))
      | return .error (.claimShape claimType)
    let #[programE, _, functionE] := system.getAppArgs | return .error (.claimShape claimType)
    let enc := inputs.appArg!
    let out := outputs.getArg! 3
    -- The input of the claim: the literal, or the literals nested to the right.
    let a ← lits.pop.foldrM (fun x rest => mkAppM ``Prod.mk #[x, rest]) last
    unless ← isDefEq (← inferType a) (inputs.getArg! 0) do return .error (.claimShape claimType)
    let ns := g ++ `certified
    let (program, id) ← match ← interpreterProgram ns g with
      | .ok result => pure result
      | .error why => return .error why
    let argsE := mkApp enc a
    let v ← match replayValue program (Replay.heap program fuel) id (← evalValues argsE) rounds with
      | .ok v => pure v
      | .error why => return .error why
    let result ← if v == (← evalValue (mkApp out (toExpr true))) then pure true
      else if v == (← evalValue (mkApp out (toExpr false))) then pure false
      else return .error .nonBoolean
    let handlerE := mkApp2 (mkConst ``Replay.heap) programE (mkNatLit fuel)
    let start := mkApp (mkConst ``Concrete.Global.initialMemory)
      (mkApp (mkConst ``Concrete.CheckedProgram.input) programE)
    let idE := mkApp (mkConst ``Closing.Input.identifier) (mkConst (ns ++ `input))
    let lhs := mkAppN (mkConst ``Replay.checkRounds)
      #[(system.getArg! 1), start, programE, handlerE, idE, argsE, mkNatLit rounds]
    let rhs ← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[functionE, mkApp out (toExpr result)]]
    let runName := ns ++ `run
    try
      discard <| addCallsTheorem runName (← mkEq lhs rhs) (← mkEqRefl rhs)
        s!"The kernel's replay of the C function of `{g}` on the literals of the goal."
    catch e => return .error (.error m!"the kernel rejects the run: {e.toMessageData}")
    let decision := mkApp2 (mkConst ``Decidable.decide) p inst
    let claimed := #[programE, system.getArg! 1, inputs.getArg! 0, functionE, enc, out,
      outputs.getArg! 4, claimType.appArg!, p, inst, claim, a, ← mkEqRefl decision]
    let run := #[start, handlerE, idE, mkNatLit rounds, mkConst runName]
    if result then return .ok (mkAppN (mkConst ``Replay.of_checkRounds) (claimed ++ run))
    let eq := mkAppN (mkConst ``Replay.decide_eq_of_checkRounds)
      (claimed ++ #[mkConst ``Bool.false] ++ run)
    return .error (← refutation decision eq m!"the C function of its decision function {g}, \
      certified with total correctness, returns false on its literals (the kernel checks the run \
      `{runName}`)")
  finally
    unlinkCallees linked

end CertiLean.Tactic.Decide

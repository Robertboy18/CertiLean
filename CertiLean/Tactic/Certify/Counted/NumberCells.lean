/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.Contract.Rows.Inline.OfNat
public meta import CertiLean.Tactic.Certify.Route.Numbers.Replay
public meta import CertiLean.Tactic.Certify.Route.Numbers.WordCall

public import CertiLean.EndToEnd.Closing.Route.CellWord
public import CertiLean.Tactic.Certify.ContractModule.Table
public import CertiLean.Tactic.Certify.Once
public import CertiLean.Tactic.Certify.Route.Claim
public import CertiLean.Tactic.Certify.Route.Numbers.Runs
public import CertiLean.Tactic.Certify.RunCheck

/-! # Numeric initializer certificates

Only the affected conversions get fresh call proofs. All other cells
keep their checked proofs, in the same dependency order.
-/

public meta section

namespace CertiLean.Tactic.Certify.CountedRoute.Numbers

open Lean Meta Lean.Compiler.LCNF
open CertiLean.EndToEnd CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open NumberInit

/-- Specialize only a replay on the actual static plan. Bind the platform
equality in the generated theorem so the result cannot be used on a different target. -/
def targetReplayUsing (start checked : Expr) : MetaM Expr := do
  let .forallE _ premise _ _ ← inferType start | throwError "expected replay premise"
  let some (_, test, _) := premise.eq? | throwError "expected replay check"
  let rule ← if test.isAppOfArity ``CellReplay.fromPlan 5 then pure ``CellReplay.SizeWord.replay_sound
    else if test.isAppOfArity ``CellBuilder.check 6 then pure ``CellReplay.SizeWord.builders_sound
    else throwError "expected a static plan"
  let target ← mkEq (mkConst ``System.Platform.numBits) (mkRawNatLit 64)
  withLocalDeclD `bits target fun bits => do
    let proof := mkAppN (mkConst rule) (#[bits] ++ test.getAppArgs ++ #[checked])
    mkLambdaFVars #[bits] (mkApp start proof)

/-- Evaluate the target replay inline when there is only one consumer. -/
def targetReplay (start : Expr) : MetaM Expr :=
  targetReplayUsing start RunCheck.trueRefl

/-- A nullary function that produces a word literal can be certified
without applying the small-word rule of the ordinary counted route. -/
def word : List (Decl .impure) → Bool
  | [d] => match d.value with
    | .code code => d.params.isEmpty && Literal.accepts code
    | _ => false
  | _ => false

/-- Traverse the two kinds of proof in dependency order. Literal bodies
need only their individual entries, not a table of callees. -/
def units {α : Type} (entries : List Expr) (names : List Name)
    (literals : NameMap (Name × Module.Member)) (claims : Array α)
    (ordinary : Expr → α → Expr) : MetaM (List Expr × Array (Option α)) := do
  let mut result := #[]
  let mut atIndex := #[]
  let mut j := 0
  for entry in entries, name in names do
    if let some (_, { input, .. }) := literals.find? name then
      let declaration := mkApp (mkConst ``Closing.Input.declaration) input
      result := result.push (mkAppN (mkConst ``CellUnit.mk)
        #[entry, mkApp (mkConst ``Closing.Input.code) input,
          ← mkListLit (← inferType declaration) [declaration],
          ← mkListLit (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name)
            (mkConst ``Clight.Ident)) [], ← mkListLit Once.cellType [], ← Answers.externsE false,
          toExpr false])
      atIndex := atIndex.push none
    else
      let some claim := claims[j]? | throwError "missing initializer of {name}"
      result := result.push (ordinary entry claim)
      atIndex := atIndex.push (some claim)
      j := j + 1
  return (result.toList, atIndex)

/-- Build the call proof from the same header slice as the ordinary cell
and the external declaration for the big branch of that helper. -/
private def conversion (evaluation : Evaluation) (selection : ContractModule.ProgramSelection)
    (q : Cast) (read : Once.Read) (input ids inits unit init : Expr) (pos index : Nat)
    (listed defined parameters within : Expr) : MetaM Expr := do
  let yes := RunCheck.trueRefl
  let k := Calls.quoteScalarKind q.kind
  let cast := mkApp3 (mkConst ``Cast.mk) (toExpr q.cell) k (toExpr q.integer)
  let (symbol, found, small) ← if q.integer then do
      let some node := Calls.ofIntNodeAt? selection.ofIntNodes q.kind
        | throwError "no signed conversion at {q.name}"
      pure (node.symbol, node.member, mkApp2 selection.slicedE.getAppArgs[4]! k yes)
    else do
      let some node := Calls.ofNatNodeAtSigned? selection.ofNatNodes true q.kind
        | throwError "no natural conversion at {q.name}"
      pure (node.symbol, node.member,
        mkApp3 selection.slicedE.getAppArgs[3]! (toExpr true) k yes)
  let (id, big) := Header.Inline.OfNat.code.big q.kind
  let large ← if (evaluation.lowered.definitions.lookup id).isSome then
      Calls.loweredMember input id big
    else Calls.headerMember input id big
  let program := mkApp (mkConst ``Closing.Input.program) input
  let header := mkApp4 (mkConst ``Cast.Header.mk) cast program small large
  let target ← Once.targetE input read
  let present ← mkEqRefl (← mkSome Once.cellType (mkApp2 (mkConst ``OnceTarget.entry) program target))
  let shape ← mkEqRefl (← mkSome (mkConst ``Cast) cast)
  let cell := mkApp (mkConst ``CellUnit.cell) unit
  let same ← mkAppM ``And.intro #[← mkEqRefl (← mkAppM ``Prod.fst #[cell]),
    ← mkAppM ``And.intro #[← mkEqRefl (← mkAppM ``Prod.fst #[← mkAppM ``Prod.snd #[cell]]),
      ← mkEqRefl (mkApp (mkConst ``CellUnit.code) unit)]]
  let sites ← mkAppM ``And.intro #[← mkEqRefl (mkApp (mkConst ``Cast.type) cast),
    ← mkAppM ``And.intro #[yes,
      mkLambda `rt .default (mkConst ``Runtime.Interface) yes]]
  let line := mkApp2 (mkConst ``Closing.Input.of_lineCalleeCheck) input yes
  let proof := mkAppN (mkConst ``Cast.checked) #[cast, input, ids, inits, unit, init,
    mkRawNatLit pos, mkRawNatLit index, listed, defined, line, parameters, same,
    header, target, present, Calls.quote symbol, found, shape, sites]
  mkAppM ``And.intro #[← mkAppM ``And.right #[← mkAppM ``And.right #[within]], proof]

/-- Retain the additional proof only for a conversion of a cached number.
Creating its terms can wait until the ordinary replay fails. -/
def candidate? (evaluation : Evaluation) (decls : List (Decl .impure))
    (selection : ContractModule.ProgramSelection) (reads : List Once.Read)
    (input ids inits unit init : Expr) (pos index : Nat)
    (listed defined parameters within : Expr) : Option (MetaM Expr) := do
  let .code body := (← decls.head?).value | none
  let some q := cast? body | none
  let [read] := reads | none
  guard (read.name == q.cell)
  return conversion evaluation selection q read input ids inits unit init pos index
    listed defined parameters within

/-- Reuse the ordinary sequence, replacing just the individual readiness
proofs which need the big branch. -/
def ready (casts : Array (Nat × MetaM Expr)) (ordinary : Array Name) : MetaM Expr := do
  let mut proofs := Array.replicate ordinary.size none
  for (i, step) in casts do proofs := proofs.set! i (some (← step))
  withLocalDeclD `entry ContractModule.blockAllocation fun entry =>
    withLocalDeclD `heap ContractModule.heapType fun heap => do
      let chain ← (ordinary.zip proofs).foldrM (init := mkConst ``True.intro)
        fun (name, proof?) later => do
          let step ← match proof? with
            | some proof => pure proof
            | none => pure (mkApp2 (← Answers.constE name) entry heap)
          mkAppM ``And.intro #[step, later]
      mkLambdaFVars #[entry, heap] chain

/-- The contract of `lean_cstr_to_nat`, which reads the digits of a first decimal constant. -/
def digits : MetaM Expr :=
  mkListLit (mkConst ``Contract.Entry) [mkConst ``Contract.cstrToNatEntry]

/-- The contracts that only the initializers use (`NumberInit.used`), when the first of them returns a `decimal`
constant or not. -/
def used (decimal : Bool) : MetaM Expr := do
  let words := mkConst ``Contract.BigWord.entries
  if decimal then Answers.appended #[← digits, words] else return words

/-- All contracts that `replay` asks for: those of `used`, and those of the registry for the tagged numbers. -/
def asked (decimal : Bool) : MetaM (Array Expr) :=
  return #[mkConst ``Contract.registry, ← used decimal]

/-- The check of the full run against the static plan, at the base runtime of the scope, which has the contracts
`asked decimal`. -/
def replay (args : Array Expr) (fuel : Expr) (decimal : Bool) : MetaM Expr := do
  let runtime ← Answers.runtime
  return mkAppN (mkConst ``NumberInit.checked) (args ++ #[runtime.fact ``RouteRuntime.data,
    ← runtime.contracts (mkConst ``Contract.registry), fuel, RunCheck.trueRefl,
    ← runtime.contracts (← used decimal)])

/-- Abstract the last implication of the numeric initialization proof so
the same checked replay serves both the reader and the graph extension. -/
def allReaders (args : Array Expr) (program fuel cells : Expr) (decimal : Bool) : MetaM Expr :=
  withLocalDeclD `post (mkConst ``AfterCells) fun post => do
    let fromTie := mkApp5 (mkConst ``AfterCells.FromTie) post args[1]! program args[4]! cells
    withLocalDeclD `holds fromTie fun holds => do
      mkLambdaFVars #[post, holds] (← replay ((args.pop.set! 0 post).push holds) fuel decimal)

end CertiLean.Tactic.Certify.CountedRoute.Numbers

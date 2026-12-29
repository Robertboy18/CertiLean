/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Fresh
public import CertiLean.Tactic.Certify.Route.NestedRoot
public import CertiLean.Tactic.Certify.RecordTests
import all CertiLean.Tactic.Certify.SiblingTests

/-! # Object returns selected by switches on projected fields

Keep the source constructor choices on every path, including the
path into the tested child when an arm returns a fresh constant.
The traversal runs on the whole entry and checks the actual sequence
of reads, branches, retains and constructor operands.
-/

public meta section
namespace CertiLean.Tactic.Certify.NestedImages
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.Source.Claim
open Lean.Elab.Term (TermElabM)

private def test? : Code .impure → Option FVarId
  | .let l (.cases c) => do
    let .oproj _ x := l.value | none
    guard (c.discr == l.fvarId)
    return x
  | _ => none

private def projectedTwice (x : FVarId) : Code .impure → Bool
  | .let l (.let m _) =>
    match l.value, m.value with
    | .oproj _ y, .oproj _ z => y == x && z == l.fvarId
    | _, _ => false
  | _ => false

private def candidate? (view : Construction.Body) : Option Nat := do
  let root ← match view.code with
    | .cases c => do
      guard (c.alts.any fun a => test? a.getCode == some c.discr ||
        projectedTwice c.discr a.getCode)
      pure c.discr
    | body => test? body
  let i ← view.params.findIdx? (·.fvarId == root)
  let some j ← view.args[i]? | none
  return j

private abbrev Choices := List (Construction.Alternative × List Nat)

/-- Each descent through a source field records the corresponding runtime
slot. Initially a record projection can precede the very first switch. -/
private partial def patterns (pos : Nat) (slots : List Nat) (dom : Expr) (body : Code .impure)
    (k : Expr → Choices → Code .impure → TermElabM Expr) : TermElabM Expr :=
  SiblingTests.constructors dom fun ctor tag head => do
    let (x, branch) ← match body with
      | .cases c => do
        let some arm := selectAlt? tag c.alts.toList | throwError "missing constructor arm"
        pure (c.discr, arm)
      | _ => do
        let ind ← getConstInfoInduct (← getConstInfoCtor ctor).induct
        unless ind.ctors.length == 1 do throwError "expected a record"
        let some x := test? body | throwError "expected a test on a field"
        pure (x, body)
    let finish (fields : Array Expr) (rest : Choices) (code : Code .impure) := do
      let chosen ← Construction.alternative pos ctor fields
      k (mkAppN head fields) ((chosen, slots) :: rest) code
    unless test? branch == some x do
      return ← forallTelescope (← inferType head) fun fields _ => do
        mkLambdaFVars fields (← finish fields [] branch)
    let .let l next := branch | throwError "missing field"
    let .oproj slot _ := l.value | throwError "missing projection"
    let (_, j) ← Construction.objectSlot ctor slot
    forallBoundedTelescope (← inferType head) (some j) fun front tail => do
      let .forallE _ inner _ _ := tail | throwError "missing source field"
      mkLambdaFVars front (← patterns pos (slots ++ [slot]) inner next fun arg choices code => do
        let partialApp := mkAppN head (front.push arg)
        forallTelescope (← inferType partialApp) fun rest _ => do
          mkLambdaFVars rest (← finish (front.push arg ++ rest) choices (.let l code)))

/-- Specialize the checked route to the generated header dispatcher. -/
private def reached (ns : Name) (input : Expr) (worker shaped : Bool) : TermElabM Expr := do
  let claim := mkConst (ns ++ `refines_reached)
  if shaped then
    let (``CountedReachedRuns, args) := (← inferType claim).getAppFnArgs
      | throwError "expected the reached shape route"
    let header := #[input, mkConst (ns ++ `inline_closure), args[3]!, args[8]!, claim]
    if worker then return mkAppN (mkConst ``Dispatch.reachedHeader) header
    return mkAppN (mkConst ``Dispatch.header) (header.push (← mkEqRefl (mkConst ``Bool.true)))
  let program := mkApp (mkConst ``Closing.Input.program) input
  let runtime := mkApp (mkConst ``Field.runtime) program
  let base := (← inferType runtime).getAppArgs[1]!
  let runs := mkApp2 claim base runtime
  unless (← inferType runs).isAppOf ``CountedReachedRuns do
    throwError "expected the reached header route"
  return runs

private def below (path : Construction.Path) : TermElabM Construction.Path := do
  let j :: slots := path.slots | throwError "expected a projected result"
  unless path.index == 0 do throwError "unexpected root"
  return ⟨j, slots⟩

/-- A direct projection permits one additional layer of mixed records.
Present the parent's object fields to the ordinary input construction.
Restore the original paths before checking the output against Lean. -/
private def parent (ns : Name) (param : Param .impure) (fuel : Nat) (shaped : Bool)
    (graph runs sig : Expr) (tree : Construction.Tree) (heap : List Construction.Path)
    (choices : Choices) (value : Expr) : TermElabM Expr := do
  let (outer, []) :: rest := choices | throwError "expected a parent constructor"
  let inner ← rest.mapM fun (alt, path) => do
    let start :: slots := path | throwError "expected a child constructor"
    return ({ alt with index := start }, slots)
  let params := Array.replicate outer.info.size param
  Construction.withCases Fresh.withArgument params outer.fields (← tree.paths.mapM below)
      (← heap.mapM below) inner (views := true) fun vs roots => do
    let original : List (Construction.Path × Expr) := vs.map fun (path, v) =>
      (⟨0, path.index :: path.slots⟩, v)
    let out ← Fresh.represent tree original value none
    let roots ← mkListLit (mkConst ``FieldLayout.Root) roots.toList
    let info := SiblingTests.infoExpr outer.info
    let ready ← mkAppM ``CtorReady #[mkConst ``RuntimeLimits.lean64, info]
    let root := mkApp4 (mkConst ``NestedRoot.Parent.mk) info roots
      (← mkDecideProof (← unfoldDefinition ready)) (← mkEqRefl (mkRawNatLit outer.info.size))
    let args := (← inferType runs).getAppArgs
    let ctx ← if shaped then mkAppM ``Option.some #[mkConst (ns ++ `shapes)]
      else mkAppOptM ``Option.none #[some (mkConst ``CertiLean.Simulation.Concrete.Heap.ShapeContext)]
    let id := mkCIdent (ns ++ `input)
    let x ← elabClosed (ns ++ `total) (← `(($id).declaration.params.back!))
    let ps ← elabClosed (ns ++ `total) (← `(($id).declaration.params.toList))
    let ty ← inferType value
    let some u := (← getLevel ty).dec | throwError "expected data"
    let image ← mkAppM ``ObjectArgument.image #[out]
    return mkAppN (mkConst ``NestedRoot.total [u])
      #[mkConst (ns ++ `input), args[2]!, args[3]!, ctx, graph, runs, sig, x, ← mkEqRefl ps,
        root, ← mkEqRefl (mkConst ``Bool.true), ty, value, out, value, ← mkEqRefl value,
        mkRawNatLit fuel, ← mkEqRefl (← mkAppM ``Option.some #[image])]

private def generate (spec : Name) (d : Decl .impure) (view : Construction.Body)
    (pos : Nat) (shaped : Bool) : TermElabM Expr := do
  let ns := spec ++ `certified
  let input := mkConst (ns ++ `input)
  let graph ← checkedRecord (mkApp (mkConst ``Mixed.Closed.mk) input)
  let runs ← reached ns input view.worker?.isSome shaped
  let args := (← inferType runs).getAppArgs
  let f := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  forallBoundedTelescope (← inferType f) (some pos) fun front tail => do
    let .forallE _ dom rest _ := tail | throwError "missing source argument"
    mkLambdaFVars front (← patterns pos [] dom view.code fun arg choices branch => do
      let some (tree, heap) := view.output? branch true | throwError "unexpected object expression"
      let remaining := d.params.size - pos - 1
      forallBoundedTelescope (rest.instantiate1 arg) (some remaining) fun back _ => do
        let xs := front.push arg ++ back
        unless xs.size == d.params.size do throwError "different source arity"
        let (mask, sig) ← Construction.signature ns d.params xs
        let value := mkAppN f xs
        if d.params.size == 1 && view.worker?.isNone then
          if let .let l _ := branch then
            if let .oproj .. := l.value then
              return ← mkLambdaFVars back (← parent ns d.params[0]! view.fuel shaped graph runs
                sig tree heap choices value)
        mkLambdaFVars back (← Construction.withCases Fresh.withArgument d.params xs
          tree.paths heap choices (views := true) fun vs roots => do
            let out ← Fresh.represent tree vs value none
            view.mixed ns mask args[2]! args[3]! graph runs sig roots out value shaped))

/-- A direct or forwarded entry switching on an object field. -/
def total (spec : Name) (d : Decl .impure) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  if result.total?.isSome || !(result.fragment == "contract" || result.fragment == "shaped") then return result
  unless EmitC.Direct.isObjectType d.type && (← getEnv).contains (spec ++ `certified.refines_reached)
    do return result
  let some view := Construction.body? recording d | return result
  let some pos := candidate? view | return result
  let inputs := d.params.toList.filterMap fun p =>
    if p.type.isConstOf ``lcErased || p.type.isVoid then none
    else if EmitC.Direct.isObjectType p.type then some TotalRepresentation.retainedTree
    else some TotalRepresentation.scalar
  withObjectTotal spec result "nestedImageTotal"
      { runtime := .headerDispatcher, inputs, output := .retainedTree } do
    let proof ← generate spec d view pos (result.fragment == "shaped")
    addTheorem (spec ++ `certified.total) (← inferType proof) proof
      s!"The tested object path of {spec} returns its represented result. The input layouts \
        initialize unused scalar areas to zero. Unchecked retains require allocated children."

end CertiLean.Tactic.Certify.NestedImages

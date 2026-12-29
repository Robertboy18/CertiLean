/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.FlagLogic
public import CertiLean.Tactic.Certify.Discharge
public import CertiLean.Tactic.Certify.Fresh

/-! # Recover short-circuiting tests of Boolean fields

Read the projections once to collect all paths. Then build one layout
witness for their union, and check the code against that witness.
-/

public meta section
namespace CertiLean.Tactic.Certify.BooleanFields
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd
open Lean.Elab.Term (TermElabM)

/-- Slots are stored in reverse order to extend the path at a projection. -/
private abbrev Path := List Nat

private inductive Steps where
  | project (path : Path) (slot : Nat) (next : Steps)
  | test (path : Path) (offset : Nat) (sense : Bool) (next : Steps)
  | finish (path : Path) (offset : Nat)

/-- A switch must return the tested byte on one side. Retain every
object still in scope on the other side, including earlier parents. -/
private partial def parse (ctx : List (FVarId × Path)) (code : Code .impure) :
    Option Steps := do
  let .let l tail := code | none
  match l.value with
  | .oproj slot x =>
    let path ← ctx.lookup x
    return .project path slot (← parse ((l.fvarId, slot :: path) :: ctx) tail)
  | .sproj _ off x =>
    let path ← ctx.lookup x
    match tail with
    | .return y =>
      guard (y == l.fvarId)
      return .finish path off
    | .cases c =>
      guard (c.discr == l.fvarId)
      let a ← selectAlt? 0 c.alts.toList
      let b ← selectAlt? 1 c.alts.toList
      match a, b with
      | .return y, rest =>
        guard (y == l.fvarId)
        return .test path off true (← parse ctx rest)
      | rest, .return y =>
        guard (y == l.fvarId)
        return .test path off false (← parse ctx rest)
      | _, _ => none
    | _ => none
  | _ => none

private def Steps.branches : Steps → Bool
  | .test .. => true
  | .finish .. => false
  | .project _ _ tail => tail.branches

private def Steps.sees (path : Path) (field : CtorFieldInfo) : Steps → Bool
  | .project p i tail => (p == path && match field with
      | .object j _ => i == j
      | _ => false) || tail.sees path field
  | .test p i _ tail => (p == path && match field with
      | .scalar 1 j _ => i == j
      | _ => false) || tail.sees path field
  | .finish p i => p == path && match field with
      | .scalar 1 j _ => i == j
      | _ => false

private structure Layout where
  root : Expr
  nodes : List (Path × Expr)
  bytes : List ((Path × Nat) × Expr)

/-- The witness for a shared path is built once, regardless of how
many reads pass through it. Unobserved fields have no source value. -/
private partial def layout (steps : Steps) (path : Path) (x : Expr) : MetaM Layout := do
  let .const name _ := (← whnf (← inferType x)).getAppFn | throwError "expected a record"
  let [ctor] := (← getConstInfoInduct name).ctors | throwError "expected one constructor"
  if let some trivial := (← hasTrivialStructure? name) <|> (← hasTrivialImpureStructure? name) then
    return ← layout steps path (mkProj name trivial.fieldIdx x)
  let data ← getCtorLayout ctor
  let c := data.ctorInfo
  let info := mkApp5 (mkConst ``CtorInfo.mk) (toExpr c.name)
    (mkRawNatLit c.cidx) (mkRawNatLit c.size) (mkRawNatLit c.usize) (mkRawNatLit c.ssize)
  let ready ← mkAppM ``CtorReady #[mkConst ``RuntimeLimits.lean64, info]
  let ok ← mkDecideProof (← unfoldDefinition ready)
  let mut nodes := []
  let mut bytes := []
  let mut children := List.replicate c.size (mkConst ``Flags.any)
  let mut flags := List.replicate c.ssize (← mkNone (mkConst ``Bool))
  for field in data.fieldInfo, j in [:data.fieldInfo.size] do
    unless steps.sees path field do continue
    let value := mkProj name j x
    match field with
    | .object slot _ =>
      let part ← layout steps (slot :: path) value
      nodes := part.nodes ++ nodes
      bytes := part.bytes ++ bytes
      children := children.set slot (mkApp (mkConst ``Flags.Node.object) part.root)
    | .scalar 1 off _ =>
      unless ← isDefEq (← inferType value) (mkConst ``Bool) do
        throwError "expected a Boolean field"
      bytes := ((path, off), value) :: bytes
      flags := flags.set off (← mkSome (mkConst ``Bool) value)
    | _ => throwError "unsupported field"
  let childList ← mkListLit (mkConst ``Flags.Object) children
  let flagList ← mkListLit (mkApp (mkConst ``Option [.zero]) (mkConst ``Bool)) flags
  let root := mkApp6 (mkConst ``Flags.Node.mk) info childList flagList ok
    (← mkEqRefl (mkRawNatLit c.size)) (← mkEqRefl (mkRawNatLit c.ssize))
  return ⟨root, (path, root) :: nodes, bytes⟩

private def someRefl (value : Expr) : MetaM Expr := do
  mkEqRefl (← mkSome (← inferType value) value)

/-- Pair the computed expression with a proof for the actual emitted
declarations. The kernel checks the offsets, local names and branches. -/
private partial def deriveFlow (data : Layout) (ctx code : Expr) (steps : Steps) :
    MetaM (Expr × Expr) := do
  let (``Code.let, #[_, l, tail]) := (← whnf code).getAppFnArgs
    | throwError "expected a binding"
  let rhs ← mkAppM ``LetDecl.value #[l]
  let value ← whnf rhs
  let id ← mkAppM ``LetDecl.fvarId #[l]
  match steps with
  | .project path slot rest =>
    let (``LetValue.oproj, #[_, _, x, _]) := value.getAppFnArgs
      | throwError "expected an object projection"
    let some node := data.nodes.lookup path | throwError "missing parent"
    let some child := data.nodes.lookup (slot :: path) | throwError "missing child"
    let stored ← mkSome (mkConst ``Flags.Node) child
    let next := mkApp3 (mkConst ``Flags.bind) ctx id stored
    let (answer, run) ← deriveFlow data next tail rest
    return (answer, mkAppN (mkConst ``Flags.Flow.project)
      #[ctx, x, node, child, mkRawNatLit slot, l, tail, answer,
        ← someRefl node, ← someRefl (mkApp (mkConst ``Flags.Node.object) child),
        ← mkEqRefl rhs, run])
  | .finish path off | .test path off .. =>
    let (``LetValue.sproj, #[_, _, _, x, _]) := value.getAppFnArgs
      | throwError "expected a byte projection"
    let some node := data.nodes.lookup path | throwError "missing parent"
    let some b := data.bytes.lookup (path, off) | throwError "missing Boolean field"
    let args := #[ctx, l, b, x, node, mkRawNatLit off]
    let byte := mkAppN (mkConst ``Flags.Byte.mk) (args ++ #[
      ← someRefl node, ← someRefl (← mkSome (mkConst ``Bool) b),
      ← mkEqRefl rhs, ← mkEqRefl (← mkAppM ``LetDecl.type #[l])])
    let .test _ _ sense rest := steps
      | return (b, mkAppN (mkConst ``Flags.Flow.finish) (args.push byte))
    let (``Code.cases, #[_, c]) := (← whnf tail).getAppFnArgs
      | throwError "expected a switch"
    let alts ← mkAppM ``Array.toList #[← mkAppM ``Cases.alts #[c]]
    let selected ← whnf (← mkAppM ``selectAlt? #[mkRawNatLit sense.toUInt8.toNat, alts])
    let (``Option.some, #[_, body]) := selected.getAppFnArgs | throwError "missing continuation"
    let stop := mkApp2 (mkConst ``Code.return) (mkConst ``Purity.impure) id
    let next := mkApp3 (mkConst ``Flags.bind) ctx id (← mkNone (mkConst ``Flags.Node))
    let (answer, run) ← deriveFlow data next body rest
    return (mkApp3 (mkConst ``Flags.combine) (toExpr sense) b answer,
      mkAppN (mkConst ``Flags.Flow.branch) (args ++ #[c, body, answer, toExpr sense, byte,
        ← mkEqRefl id, ← mkEqRefl selected, ← someRefl stop, run]))

/-- Expose a source conjunction or disjunction through accessors. -/
private def operands (sense actual : Expr) : MetaM (Expr × Expr) := do
  let a ← mkFreshExprMVar (mkConst ``Bool)
  let b ← mkFreshExprMVar (mkConst ``Bool)
  let op := if sense.isConstOf ``Bool.true then ``Bool.and else ``Bool.or
  unless ← isDefEq actual (mkApp2 (mkConst op) a b) do
    throwError "source operation does not match the short-circuit switch"
  return (← instantiateMVars a, ← instantiateMVars b)

/-- A left-associated source expression can compile into a chain of
right-associated tests. Every reassociation is an equality proof. -/
private partial def agree (expected actual : Expr) : MetaM Expr := do
  if ← isDefEq expected actual then return ← mkEqRefl expected
  let (``Flags.combine, #[sense, a, b]) := expected.getAppFnArgs
    | throwError "different Boolean fields"
  let (left, right) ← operands sense actual
  if ← isDefEq a left then
    return mkApp5 (mkConst ``Flags.congr) sense a b right (← agree b right)
  let (x, y) ← operands sense left
  let combine := mkApp (mkConst ``Flags.combine) sense
  let new := mkApp2 combine x (mkApp2 combine y right)
  mkEqTrans (← agree expected new) (mkApp4 (mkConst ``Flags.assoc) sense x y right)

private def generate (spec : Name) (steps : Steps) : TermElabM Expr := do
  let ns := spec ++ `certified
  let id := mkCIdent (ns ++ `input)
  let name := ns ++ `total
  let input := mkConst (ns ++ `input)
  let graph ← checkedRecord (mkApp (mkConst ``Mixed.Closed.mk) input)
  let sig ← elabClosed name (← `((show Mixed.signature $id [none] from
    Mixed.Matches.pointer rfl rfl .nil)))
  let param ← elabClosed name (← `(($id).declaration.params[0]!))
  let params ← mkEqRefl (← mkListLit (← inferType param) [param])
  let live ← mkEqRefl (mkConst ``Bool.false)
  let fn := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  let .forallE binder dom _ bi ← inferType fn | throwError "expected a predicate"
  let refines := mkConst (ns ++ `refines)
  let args := (← inferType refines).getAppArgs
  let runs := mkAppN (mkConst ``Field.header)
    #[input, mkConst (ns ++ `inline_closure), args[3]!, args[6]!, refines]
  withLocalDecl binder bi dom fun x => do
    let result := mkApp fn x
    unless ← isDefEq (← inferType result) (mkConst ``Bool) do throwError "expected a Boolean result"
    let data ← layout steps [] x
    let ctx := mkApp2 (mkConst ``Flags.start) (← mkAppM ``Param.fvarId #[param]) data.root
    let (answer, flow) ← deriveFlow data ctx (mkConst (ns ++ `code)) steps
    let same ← agree answer result
    mkLambdaFVars #[x] (mkAppN (mkConst ``Flags.total)
      #[input, graph, runs, param, params, live, sig, data.root, answer, result, same, flow])

/-- Recognize a sequence of object projections interleaved with tests
on stored Boolean fields. All projected values refer to the same input. -/
def total (spec : Name) (d : Decl .impure) (result : Certified) : DecisionM Certified := do
  let #[param] := d.params | return result
  let .code code := d.value | return result
  unless result.fragment == "shaped" && (← getEnv).contains (spec ++ `certified.inline_closure) do
    return result
  let some steps := parse [(param.fvarId, [])] code | return result
  unless steps.branches do return result
  withObjectTotal spec result "booleanFieldTotal"
    { runtime := .headerDispatcher, output := .scalar, inputs := [.booleanFields] } do
    let proof ← generate spec steps
    addTheorem (spec ++ `certified.total) (← inferType proof) proof
      s!"Every represented input terminates with the Boolean result of {spec}."

end CertiLean.Tactic.Certify.BooleanFields

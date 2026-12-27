/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Arithmetic.DispatcherRoute
public import CertiLean.Tactic.Certify.Arithmetic.ScaleRoute
public import CertiLean.Tactic.Certify.Arithmetic.WarmTotal
public import CertiLean.Tactic.Certify.Once

/-!
# The dispatcher theorem of the `Int` scaling route

`Scale.totalProof?` proves `Scale.WarmTotal` from the theorem `warm` (the `Scale.WarmReturns` of
`Scale.build?`) for a root with exactly one once read. It matches the root's lowered Clight
function against the shape of `WarmBinary.Site.body` (one parameter, two variables, the once read
of the constant, then the call of the `lean.h` function of the operation) to get the identifiers
of the site, discharges the fields of `WarmBinary.Ready` (the call target by `Calls.targetProof`,
the once function by `Calls.dispatcherMember?`, the equations by `rfl` and the other fields by
`decide`), takes the slice, the `lean_unbox` membership and determinism from `dispatcherProofs?`,
and applies `Scale.total`. The kernel checks the body of the function against the program, since
the site records only identifiers. `Tactic.Certify.ContractCells` adds the result as
`f.certified.total_warm`.
-/

public meta section

namespace CertiLean.Tactic.Certify.Scale
open Lean Meta
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Tactic.Header WarmBinary IntArithRun

/-- Extract just the variable names. The kernel checks the complete body against
the original program, including the global arguments, types and continuations. -/
private def site? (fn : Clight.Function) (read : Once.Read) : Option Expr := do
  let [(a,_)] := fn.parameters | none
  let [(b,_),(c,_)] := fn.variables | none
  let .label label (.sequence (.sequence (.sequence _ (.call (some t) _ _)) _)
      (.sequence (.sequence (.sequence _ (.call (some u) (.variable id _) _)) _) _)) := fn.body
    | none
  let layout := mkAppN (mkConst ``Layout.mk) #[toExpr a, toExpr b, toExpr c, toExpr t, toExpr u, toExpr id]
  return mkApp5 (mkConst ``Site.mk) layout (toExpr label) (Once.identifierE read.cName)
    (Once.identifierE (read.cName ++ "_once")) (Once.identifierE read.initName)

/-- Discharge the layout conditions in field order. For equations use the small
side as the reflexivity witness so the kernel reduces the compiler output once. -/
private def readyProof (context : Module.Context) (input program fn site : Expr)
    (kind : IntArithClight.Kind) (once : Expr) : MetaM Expr := do
  let ids := mkApp2 (mkConst ``lp64OnceIds) (toExpr "lean_obj_once") (toExpr "lean_obj_once_cold")
  let callee := mkApp (mkConst ``lp64Function) (Calls.quoteIntKind kind)
  let mut proof := mkApp5 (mkConst ``Ready.mk) program fn callee site ids
  for _ in getStructureFields (← getEnv) ``Ready do
    let .forallE field dom _ _ ← inferType proof | throwError "incomplete layout"
    let arg ← if field == `target then
        Calls.targetProof context.evaluation input (← Calls.namesNodup input)
          (LP64ClightContext.sourceIdentifier kind.symbol) dom
      else if field == `once then pure once
      else if let some (_, _, rhs) := dom.eq? then mkEqRefl rhs
      else mkDecideProof dom
    proof := mkApp proof arg
  return proof

/-- Compose the warm memory certificate, the header slice and the checked call graph. -/
def totalProof? (context : Module.Context) (input : Expr) (reads : List Once.Read)
    (warm : Name) : MetaM (Option Expr) := do
  let [read] := reads | return none
  let args := (← inferType (mkConst warm)).getAppArgs
  let #[_, program, _, _, _, _, function, op, _, _] := args | return none
  let kind : IntArithClight.Kind ← match op.constName? with
    | some ``Op.mul => pure (.binary .mul)
    | some ``Op.tdiv => pure (.division .tdiv)
    | some ``Op.ediv => pure (.division .ediv)
    | _ => return none
  let j :: _ := context.members | return none
  let some root := context.evaluation.definitions[j]? | return none
  let source := LP64ClightContext.sourceIdentifier
  let some (.function (.internal fn)) :=
    context.evaluation.lowered.definitions.lookup (source root.definition.name) | return none
  let some site := site? fn read | return none
  let some (_, once) ← Calls.dispatcherMember? context.evaluation input (source read.once) | return none
  let some (slice, unbox, det) ← dispatcherProofs? context input program function kind | return none
  let ready ← readyProof context input program function site kind once
  let start := mkAppN (mkConst ``total) (args ++ #[mkConst warm, site, toExpr read.name])
  let .forallE _ member _ _ ← inferType start | return none
  let start := mkApp start (← mkDecideProof member)
  let .forallE _ stored _ _ ← inferType start | return none
  let some (_, _, rhs) := stored.eq? | return none
  return some (mkApp5 start (← mkEqRefl rhs) slice unbox ready det)

end CertiLean.Tactic.Certify.Scale

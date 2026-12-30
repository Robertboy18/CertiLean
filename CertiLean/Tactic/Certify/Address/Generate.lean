/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Tactic.Certify.CheckedTable.HeaderProof
public meta import CertiLean.Tactic.Certify.CheckedTable.WithTables
public import CertiLean.Tactic.Certify.Address.Codes
public import CertiLean.Tactic.Certify.Address.Initial

/-!
# Generating the checked address-reader proof

The selected declaration or one of its actual callees must invoke
the primitive. Only that call gets the extra contract.
-/

public meta section

namespace CertiLean.Tactic.Certify.TableRoute

open Lean Elab Meta Compiler.LCNF
open Lean.Elab.Term (TermElabM)
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd

/-- The single primitive in the address table. -/
def addressOp? (name : Name) : Option Expr :=
  if name == ``ptrAddrUnsafe then some (mkConst ``Unit.unit) else none

/-- Check the complete file at an arbitrary caller allocation and placement.
The ordinary map remains polymorphic in the runtime. -/
private def publishAddress (p : Prepared) (hooks : Module.Hooks) (ctx : Module.Context)
    (ns : Name) : TermElabM Expr := do
  let input := p.first
  let program := mkApp (mkConst ``Closing.Input.program) input
  let need := mkApp2 (mkConst ``CheckedTable.File.need) input p.file
  let switches := CountedRoute.needsOf ctx.evaluation p.targets.selected.plan.bodies
  let form := if switches.scalars then CountedRoute.ScalarForm.filled else .unread
  let stores := CountedRoute.usesCheckedStore p.targets.selected.plan.bodies
  let ordinary ← p.ordinaryEntries stores
  let defined ← p.addDefinedAt hooks ctx ns stores
  withLocalDeclD `gives Answers.typeE fun gives =>
  withLocalDeclD `placement (mkConst ``Address.Placement) fun placement =>
  withLocalDeclD `origin (mkConst ``BlockAllocation) fun origin => do
    let table := mkApp2 (mkConst ``Address.table) placement origin
    let entries := mkApp (mkConst ``Address.entries) placement
    let op := mkConst ``Unit.unit
    let ops ← mkListLit p.opType [op]
    let member ← mkAppM ``List.mem_singleton_self #[op]
    let all := mkLambda `op .default p.opType member
    let outside := mkLambda `op .default p.opType (.proj ``And 1 (mkConst ``Address.outside))
    let layout ← p.addLayout hooks ns #[placement, origin] table ops all outside
    let bodies ← p.addBodies hooks ns #[placement, origin] table (mkConst ``Address.bindings)
    let externs := mkApp (mkConst ``Source.Model.Externs.tables) gives
    let asked ← mkAppM ``HAppend.hAppend #[ordinary, entries]
    Answers.withRuntime program externs asked fun rt => do
      let (tables, map) ← p.headerProofAt .ordinary stores rt gives defined
      let maps ← mkLambdaFVars #[gives, placement, rt.base, rt.proof]
        (← mkAppM ``And.intro #[tables, map])
      let file := #[input, p.file, input, ordinary]
      let checkedFile := file.push (toExpr stores)
      let (_, head) ← finishChecks <| mkAppN (mkConst ``Address.Verified.mk)
        (checkedFile ++ #[RunCheck.trueRefl, layout, bodies])
      let proof := mkApp3 head maps (← p.firstMem) (← p.lookup)
      let checked := ns ++ `verified
      discard <| hooks.addTheorem checked (mkAppN (mkConst ``Address.Verified) checkedFile) proof
        "Every recorded helper has a checked body and every address read the exact LP64 prototype."
      discard <| hooks.addTheorem (ns ++ `refines_graph)
        (mkAppN (mkConst ``Address.GraphRuns) file)
        (mkAppN (mkConst ``Address.Verified.graphRuns) (checkedFile.push (mkConst checked)))
        "Build the memory of any extended argument graph before choosing its address placement."
      -- From an empty static table the graph can start at the actual
      -- initialized C program. Both empty tables are checked by the kernel.
      if p.targets.selected.reads.isEmpty then
        let mut run := mkAppN (mkConst ``Address.Verified.fromInitial) (checkedFile.push (mkConst checked))
        for _ in [:2] do
          let .forallE _ test _ _ ← inferType run | throwError "missing table check"
          let some (_, _, nil) := test.eq? | throwError "expected the empty table"
          run := mkApp run (← mkEqRefl nil)
        discard <| hooks.addTheorem (ns ++ `refines_address_graph)
          (mkAppN (mkConst ``Address.FromInitial) file) run
          "From the initialized program, construct each caller graph before observing its addresses."
      let valueType ← mkArrow (mkConst ``Name) (mkConst ``SourceValue)
      let codeType ← mkArrow (mkConst ``Name) (mkConst ``Value)
      withLocalDeclD `value valueType fun value => do
        let cells := mkApp3 (mkConst ``CheckedTable.File.TypedCells) input p.file value
        let some typedType ← unfoldDefinition? cells | throwError "expected the recorded once cells"
        withLocalDeclD `typed typedType fun typed =>
        withLocalDeclD `codes codeType fun codes => do
          let warm := mkApp3 (mkConst ``CheckedTable.File.warm) input p.file value
          let (held, premise) := form.premise need program warm
          let args := #[input, p.file, input, placement, origin, value, codes,
            ordinary, gives, rt.base, held.beta #[codes], toExpr stores, mkConst checked, rt.proof,
            typed, premise.beta #[codes]]
          let term := if switches.closures then
              mkAppN (mkConst ``Address.Verified.reachedWithCallbacks) args
            else mkAppN (mkConst ``Address.Verified.reached) (args.push CountedRoute.falseE)
          let body ← mkLambdaFVars #[gives, placement, origin, rt.base, rt.proof, value, typed, codes] term
          let name := ns ++ `refines
          discard <| hooks.addTheorem name (← inferType body) body
            "Every terminating source call refines at reached memories with the specified placement."
          return mkConst name

/-- Use the ordinary target list, including the real integer comparison
and conversion helpers, and check every additional primitive call. -/
def checkAddress (hooks : Module.Hooks) (ctx : Module.Context) (ns : Name)
    (recording : Recording) (input : Expr) : TermElabM (Expr × Prepared) := do
  let p ← prepare hooks ctx ns recording input (mkConst ``Unit) addressOp? id false
  return (← publishAddress p hooks ctx ns, p)

/-- Use the recorded initialization sequence before placing any caller arguments. -/
def addressStep (p : Prepared) (ns : Name) (_init more ids : Expr) : MetaM Expr :=
  p.readerStep ns ``Address.Verified.afterTied more ids

/-- A closure-bearing startup fixes the code map used for every extension. -/
def addressAtCodes (p : Prepared) (ns : Name) (more ids : Expr) : MetaM Expr :=
  p.readerStep ns ``Address.Verified.afterCodes more ids

end CertiLean.Tactic.Certify.TableRoute

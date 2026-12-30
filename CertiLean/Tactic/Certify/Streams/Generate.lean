/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.Tactic.Certify.CheckedTable.Publish
public meta import CertiLean.Tactic.Certify.Static.Initial
public import CertiLean.Tactic.Certify.Streams.MethodGraphs

/-!
# Certifying a file with thread-local stream reads

Only getter names select the extra table. All ordinary calls, value
operations and closure applications retain their original checks. The
recorded function declarations determine the enabled streams.
-/

public meta section

namespace CertiLean.Tactic.Certify.TableRoute

open Lean Elab Meta Compiler.LCNF
open Lean.Elab.Term (TermElabM)
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd

open CertiLean.Source.Model (StreamChannel)

/-- The extra operation for a source call, if this is a stream read. -/
def streamOp? (name : Name) : Option Expr :=
  if name == ``IO.getStdin then some (mkConst ``StreamChannel.stdin)
  else if name == ``IO.getStdout then some (mkConst ``StreamChannel.stdout)
  else if name == ``IO.getStderr then some (mkConst ``StreamChannel.stderr)
  else none

/-- The layout check uses disjointness from all ordinary table names. -/
private def streamOutside : MetaM Expr :=
  withLocalDeclD `op (mkConst ``StreamChannel) fun op =>
    mkLambdaFVars #[op] (.proj ``And 1 (mkApp (mkConst ``StdStream.outside) op))

/-- Interpret the present declarations as a table by checking each
function definition against the expected prototype in the kernel. -/
private def streamLinks (program slots : Expr) : MetaM Expr := do
  let required := mkApp2 (mkConst ``StdStream.Matches) program slots
  let some eq ← unfoldDefinition? required | throwError "expected the getter definition check"
  let proof ← mkLambdaFVars #[slots] (← Counted.reflProof eq)
  return mkApp2 (mkConst ``StdStream.linked_of_check) program proof

/-- Check all bodies at every assignment of well-typed cells and every stream binding. -/
private def certifyStreams (hooks : Module.Hooks) (ns : Name)
    (p : Prepared) (layout defined links : Expr) : TermElabM Expr := do
  let proof := mkAppN (mkConst ``StdStream.certify)
    #[p.first, p.file, RunCheck.trueRefl, layout, ← p.internal]
  let proof := mkAppN proof #[defined, CountedRoute.falseE, RunCheck.trueRefl, links]
  let proof := mkApp proof (← p.bodiesWithin (← inferType proof).bindingDomain!)
  let name := ns ++ `bodies
  discard <| hooks.addTheorem name (← inferType proof) proof
    "Checked getter declarations, tables and bodies in every program containing this file."
  return mkConst name

/-- Check the empty cell table and the exact list of statics, before
specializing the theorem to the file's static data or the empty world. -/
private def checkTables (proof : Expr) : MetaM Expr := do
  let proof := mkApp proof (← Counted.reflProof (← inferType proof).bindingDomain!)
  return mkApp proof (← Counted.reflProof (← inferType proof).bindingDomain!)

/-- Build a plan from the recorded translation unit. The kernel checks
the static objects, their closure names and every pointer read from them. -/
private def staticGraphs (hooks : Module.Hooks) (ctx : Module.Context)
    (ns : Name) (recording : Recording) (p : Prepared) (runs : Expr) : TermElabM Expr := do
  let statics := p.targets.selected.reads.statics
  let { positions, splits, functions } ← match StaticInitial.plan ctx.evaluation recording statics with
    | .ok tables => pure tables
    | .error reason => throwError "{reason}"
  let items ← mkAppM ``EmitC.Surface.TranslationUnit.items
    #[← mkAppM ``EmitC.Program.Certificate.surfaceUnit
      #[mkApp (mkConst ``Closing.Input.programCertificate) p.first]]
  let plan := ns ++ `static_plan
  hooks.addDefinition plan (mkConst ``StaticPlan)
    (mkAppN (mkConst ``StaticPlan.ofTables)
      #[items, toExpr positions, toExpr splits, toExpr functions])
    "The static objects reached by the file, including the code addresses of stored closures."
  let proof ← checkTables <| mkAppN (mkConst ``StdStream.ProgramRuns.staticGraphs)
    #[p.first, p.file, p.first, runs, mkConst plan, toExpr statics.toList]
  let table ← mkEqRefl (mkApp (mkConst ``EmitC.ToClight.shapeTable) items)
  let proof := mkApp proof (mkAppN (mkConst ``StaticPlan.sound_of_check)
    #[mkConst plan, items, table, RunCheck.trueRefl])
  let expected := (← inferType proof).bindingDomain!
  let_expr StaticPlan.Named _ context := expected | throwError "expected a static code map check"
  let named := mkApp3 (mkConst ``StaticPlan.named_of_check) (mkConst plan) context RunCheck.trueRefl
  return mkApp3 proof named RunCheck.trueRefl RunCheck.trueRefl

/-- Publish the graph corollary with no assumptions on caller memory,
for every thread binding to live roots of the chosen graph. -/
private def publishGraphs (hooks : Module.Hooks) (ctx : Module.Context)
    (ns : Name) (recording : Recording) (p : Prepared) (runs : Expr) : TermElabM Unit := do
  let proof ← if p.targets.selected.reads.statics.isEmpty then
    checkTables <| mkAppN (mkConst ``StdStream.ProgramRuns.graphRuns) #[p.first, p.file, p.first, runs]
  else staticGraphs hooks ctx ns recording p runs
  let graph := ns ++ `refines_graph
  discard <| hooks.addTheorem graph (← inferType proof) proof
    "Every caller graph has a counted layout. Any live roots may supply the fixed thread \
      streams, with the usual closure-call premise covering all methods."
  let rule := if p.targets.selected.reads.statics.isEmpty then ``StdStream.ProgramGraphs.methods
    else ``StdStream.StaticProgramGraphs.methods
  let methods ← mkAppM rule #[mkConst graph, ← p.firstMem]
  let methods := mkApp methods (← Counted.reflProof (← inferType methods).bindingDomain!)
  discard <| hooks.addTheorem (ns ++ `over_stream_methods) (← inferType methods) methods
    "Execution with independently certified methods in each containing program. Includes arbitrary \
      outside callbacks when all closures reached from the call and thread roots are certified."

/-- Check the entire stream file. Embedded callers can reuse the certified
bodies and declaration metadata without publishing a second root. -/
def checkStreamsWith (adjust : RouteConfig → RouteConfig) (hooks : Module.Hooks)
    (ctx : Module.Context) (ns : Name) (recording : Recording) (input : Expr) :
    TermElabM (Expr × Prepared) := do
  let op := mkConst ``StreamChannel
  let p ← prepare hooks ctx ns recording input op streamOp? adjust true
  let program := mkApp (mkConst ``Closing.Input.program) input
  let defined ← p.addDefined hooks ctx ns
  let rootsType ← mkArrow op (mkConst ``SourceAddress)
  let slotsType ← mkArrow op (mkConst ``Block)
  withLocalDeclD `roots rootsType fun roots => do
    let table := mkApp (mkConst ``StreamChannel.table) roots
    let layout ← p.addLayout hooks ns #[roots] table (mkConst ``StdStream.channels)
      (mkConst ``StdStream.all) (← streamOutside)
    withLocalDeclD `slots slotsType fun slots => do
      let certified ← certifyStreams hooks ns p layout defined (← streamLinks program slots)
      return (certified, p)

/-- A standalone stream file needs only its own heap invariants. -/
def checkStreams (hooks : Module.Hooks) (ctx : Module.Context) (ns : Name)
    (recording : Recording) (input : Expr) : TermElabM (Expr × Prepared) :=
  checkStreamsWith id hooks ctx ns recording input

/-- Generate a counted certificate for the caller and all its helpers.
The result contains the application and placement conditions of
`StdStream.ProgramRuns`, with the actual code map and the same runtime bindings
on every call. -/
def addStreams (hooks : Module.Hooks) (ctx : Module.Context) (ns : Name)
    (recording : Recording) (input : Expr)
    (optional : String → TermElabM Unit → TermElabM Unit := fun _ act => act) : TermElabM Expr := do
  let (certified, p) ← checkStreams hooks ctx ns recording input
  let proof := mkAppN (mkConst ``StdStream.Certified.programRuns)
    #[input, p.file, input, certified, ← p.firstMem, ← mkEqRefl p.file]
  let type := mkApp3 (mkConst ``StdStream.ProgramRuns) input p.file input
  let name := ns ++ `refines
  discard <| hooks.addTheorem name type proof
    "The emitted function refines calls in each containing program with fixed streams and the \
      counted premise on code applied by the caller."
  -- A graph must construct its own initial memory. A caller with once cells
  -- or globals assigned at startup still gets the proof at the actual placement.
  if p.targets.selected.reads.cells.isEmpty then
    optional "stream graphs" <| publishGraphs hooks ctx ns recording p (mkConst name)
  return mkConst name

end CertiLean.Tactic.Certify.TableRoute

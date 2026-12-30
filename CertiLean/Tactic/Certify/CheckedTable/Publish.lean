/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.Tactic.Certify.CheckedTable.Generate

/-!
# Publishing checked layouts and bodies

The same prepared file can have different operational parameters, including
runtime answers or the addresses of external roots. Abstract those parameters
before storing the proofs. Every check still uses the concrete emitted
functions and the complete recorded member list.
-/

public meta section

namespace CertiLean.Tactic.Certify.TableRoute

open Lean Elab Meta Compiler.LCNF
open Lean.Elab.Term (TermElabM)
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd

namespace Prepared

/-- Check the layout for all parameters, stored values and typing proofs.
Return the theorem constant, with parameters in the order of `paramVars`. -/
def addLayout (p : Prepared) (hooks : Module.Hooks) (ns : Name) (paramVars : Array Expr)
    (table ops all outside : Expr) : TermElabM Expr := do
  let valueType ← mkArrow (mkConst ``Name) (mkConst ``SourceValue)
  withLocalDeclD `value valueType fun value => do
    let typedType := mkApp3 (mkConst ``CheckedTable.File.TypedCells) p.first p.file value
    withLocalDeclD `typed typedType fun typed => do
      let proof ← p.layout table value ops all outside typed
      let binders := paramVars ++ #[value, typed]
      let body ← mkLambdaFVars binders proof
      let name := ns ++ `layout
      discard <| hooks.addTheorem name (← inferType body) body
        "Name separation, stored values and in-place checks for every function of the file."
      return mkConst name

/-- A one-operation table has a complete enumeration by definition.
Use the library's singleton membership proof for every such table. -/
def addSingletonLayout (p : Prepared) (hooks : Module.Hooks) (ns : Name)
    (table outside : Expr) : TermElabM Expr := do
  let unit := mkConst ``Unit
  let op := mkConst ``Unit.unit
  let ops ← mkListLit unit [op]
  let member ← mkAppM ``List.mem_singleton_self #[op]
  p.addLayout hooks ns #[] table ops (mkLambda `op .default unit member) outside

/-- Assemble a file from independently checked groups of members. Each
group still uses the whole file's map, call targets and heap conditions.
List.forall_mem_append combines the proofs in the recorded order. -/
def publishGroups (hooks : Module.Hooks) (ns : Name) (binders : Array Expr)
    (predicate : Expr) (facts : List (Expr × Expr)) : TermElabM Expr := do
  let input := mkConst ``Closing.Input
  -- A large case tree can cost more than dozens of simple definitions.
  -- Pack from the end so each list keeps its source order and can be
  -- prepended to the already checked suffix. The sizes affect only the cuts.
  if facts.length ≤ 1 then return ← Module.forallMem input predicate facts
  let mut groups := #[]
  let mut current := []
  let mut weight := 0
  for pair in facts.reverse do
    let size ← pair.2.numObjs
    if current.length == 24 || (!current.isEmpty && weight + size > 40 * 1024) then
      groups := groups.push current
      current := []
      weight := 0
    current := pair :: current
    weight := weight + size
  if groups.isEmpty then return ← Module.forallMem input predicate facts
  let mut tail ← mkListLit input []
  let mut combined := mkApp2 (mkConst ``List.forall_mem_nil [0]) input predicate
  let mut index := 0
  for group in groups.push current do
    let members ← mkListLit input (group.map Prod.fst)
    let checked ← Module.forallMemType input predicate members
    let name := Name.str ns s!"bodyGroup{index}"
    discard <| hooks.addTheorem name (← mkForallFVars binders checked)
      (← mkLambdaFVars binders (← Module.forallMem input predicate group))
      "Checked calls and bodies for a contiguous group of members, using the full target map."
    let previous ← Module.forallMemType input predicate tail
    let joined := mkApp3 (mkConst ``List.append [0]) input members tail
    combined := mkAppN (mkConst ``Iff.mpr)
      #[← Module.forallMemType input predicate joined, mkApp2 (mkConst ``And) checked previous,
        mkApp4 (mkConst ``List.forall_mem_append [0]) input predicate members tail,
        mkApp4 (mkConst ``And.intro) checked previous (mkAppN (mkConst name) binders) combined]
    tail := joined
    index := index + 1
  return combined

/-- Check all body witnesses at every runtime and ghost. A fixed application
relation can be supplied for files without application nodes. Otherwise
the relation is quantified alongside the file's stored values. -/
def addBodies (p : Prepared) (hooks : Module.Hooks) (ns : Name) (paramVars : Array Expr)
    (table bindings : Expr) (apply? : Option Expr := none) : TermElabM Expr := do
  let valueType ← mkArrow (mkConst ``Name) (mkConst ``SourceValue)
  let program := mkApp (mkConst ``Closing.Input.program) p.first
  withLocalDeclD `value valueType fun value => do
    let check (app : Expr) (args : Array Expr) : TermElabM Expr :=
      withLocalDecl `target .implicit (mkConst ``Interface) fun rt =>
      withLocalDecl `ghost .implicit (mkConst ``MpzGhost) fun g => do
        let layerType := mkApp4 (mkConst ``RouteLayers) program rt g (toExpr true)
        withLocalDeclD `layers layerType fun layers => do
          let type := p.bodyTarget table bindings value app rt g layers
          let (predicate, facts) ← p.bodyProofsAt type rt
          let binders := paramVars ++ #[value] ++ args ++ #[rt, g, layers]
          let proof ← publishGroups hooks ns binders predicate facts
          let name := ns ++ `bodies
          discard <| hooks.addTheorem name (← mkForallFVars binders type)
            (← mkLambdaFVars binders proof)
            "The generated witnesses check every recorded body at its emitted call sites."
          return mkConst name
    match apply? with
    | some app => check app #[]
    | none => withLocalDeclD `apply (mkConst ``CheckedTable.Application) fun app => check app #[app]

/-- Additional ownership operations are proved separately at their
original names. Keep the body exclusions unchanged. -/
def excludedAt (p : Prepared) (stores : Bool) : MetaM Expr := do
  let excluded := mkApp2 (mkConst ``CheckedTable.File.excluded) p.first p.file
  if stores then mkAppM ``List.append #[mkConst ``ownedNames, excluded]
  else pure excluded

/-- Use the ordinary counted route to validate the table calls of this
translation unit. The operation-specific declarations are checked separately. -/
def addDefinedAt (p : Prepared) (hooks : Module.Hooks) (ctx : Module.Context) (ns : Name)
    (stores : Bool) : TermElabM Expr := do
  let program := mkApp (mkConst ``Closing.Input.program) p.first
  let need := mkApp2 (mkConst ``CheckedTable.File.need) p.first p.file
  let excluded ← p.excludedAt stores
  let nodup ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none,
      mkApp (mkConst ``Closing.Input.programCertificate) p.first]
  let functions := ns ++ `table_functions
  CountedRoute.addTableFunctions hooks ctx functions p.first program
  let defined ← CountedRoute.tablesDefined ctx.evaluation need p.first program nodup excluded
    (mkConst functions)
  let name := ns ++ `tables_defined
  discard <| hooks.addTheorem name
    (mkApp3 (mkConst ``TablesDefined) need program excluded) defined
    "The ordinary runtime calls in the file have their declared prototypes."
  return mkConst name

/-- Check the entire ordinary table at the file's original exclusions. -/
def addDefined (p : Prepared) (hooks : Module.Hooks) (ctx : Module.Context) (ns : Name) :
    TermElabM Expr :=
  p.addDefinedAt hooks ctx ns false

/-- The root selected by `Forward.checkMembers` is the first declaration.
The resulting membership is checked against the prepared file. -/
def firstMem (p : Prepared) : MetaM Expr := do
  let type := mkConst ``Closing.Input
  let tail ← mkListLit type (p.members.toList.drop 1 |>.map (·.input))
  return mkApp3 (mkConst ``List.Mem.head [0]) type p.first tail

/-- Internal-only preparation sets the map to the module's own definitions.
The consuming theorem checks the right-hand side of this equation. -/
def internal (p : Prepared) : MetaM Expr := mkEqRefl p.targets.functionsE

/-- Verify a prepared file wherever the linker placed it. The kernel
reduces each witness with the larger program still a variable. -/
def bodiesWithin (p : Prepared) (goal : Expr) : MetaM Expr :=
  forallTelescope goal fun binders body => do
    let #[whole, contains, starts] := binders.extract 0 3
      | throwError "expected a program, inclusion proof and initial memory"
    let some runtime := body.getAppArgs[2]?
      | throwError "expected the linked body check"
    let predicate ← Module.memPredicate (← whnf body)
    let mut checked := []
    for m in p.members, wit in p.witnesses do
      let callee := mkAppN (mkConst ``Closing.Input.RouteCalleeReady.calleeWithin)
        #[m.input, whole, m.ready, contains, starts, runtime]
      let proof ← discharge (predicate.beta #[m.input]) [callee, wit]
      checked := (m.input, proof) :: checked
    mkLambdaFVars binders (← Module.forallMem (mkConst ``Closing.Input) predicate checked.reverse)

end Prepared

/-- Fill the remaining program checks by reflexivity. Leave all universally
quantified run arguments untouched. -/
def finishChecks (proof : Expr) : MetaM (Expr × Expr) := do
  let mut proof := proof
  let mut type ← inferType proof
  while type.isForall && type.bindingDomain!.isAppOf ``Eq do
    let term ← Counted.reflProof type.bindingDomain!
    proof := mkApp proof term
    type := type.bindingBody!.instantiate1 term
  return (type, proof)

end CertiLean.Tactic.Certify.TableRoute

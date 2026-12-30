/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Tactic.Certify.CheckedTable.HeaderProof
public meta import CertiLean.Tactic.Certify.CheckedTable.WithTables
public meta import CertiLean.Tactic.Certify.OpenCalls.Interface
public import CertiLean.Tactic.Certify.OpenCalls.Check

/-!
# Generating proofs for calls of external declarations

A full application can name a standard extern or a Lean function
declared by another compilation unit. A Lean definition included in
the checked file cannot be imported. The kernel checks the prototype,
the calling convention, argument erasure and the complete caller.
-/

public meta section

namespace CertiLean.Tactic.Certify.TableRoute

open Lean Elab Meta Compiler.LCNF
open Lean.Elab.Term (TermElabM)
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd
open CertiLean.EmitC

/-- Infer exactly the parameters present in C. The standard extern
convention omits erased arguments. Ordinary calls drop void arguments
and retain erased ones. -/
private def importOf? (info : Direct.FunctionInfo) : Option OpenCalls.Import := do
  let (symbol, drop, standard) ← match info.callMode with
    | .standardExtern s => some (s, DroppedParameter, true)
    | .ordinary =>
      guard (info.referenceMode == .ordinary && !info.signature.params.isEmpty)
      guard info.declarationIsExternal
      some (info.cName, (fun p => p.type.isVoid), false)
    | _ => none
  let name := info.signature.name
  guard (!Source.primNames.contains name && !CertiLean.Runtime.Primitives.tableNames.contains name)
  let params := info.signature.params.toList
  let types ← (params.filter (!drop ·)).mapM fun param => do
    (ToClight.ofType LP64ClightContext.context (← Direct.ofImpureType? param.type)).toOption
  let ret ← Direct.ofImpureType? info.signature.type
  let result ← (ToClight.ofType LP64ClightContext.context ret).toOption
  let scalar := if ret == .leanObjectPointer then none else info.signature.type.constName?
  let unprototyped := if standard then types.isEmpty else info.unprototypedImport types.isEmpty
  return ⟨name, symbol, params.map drop, types, result, scalar, unprototyped⟩

/-- Find the externally implemented full applications in the selected
bodies only. Keep the order of the compiler's function table. -/
def importsOf (evaluation : Evaluation) (members : List Nat) : List OpenCalls.Import :=
  let decls := CountedRoute.declarationsOf evaluation members
  let collect : StateM NameSet Unit := do
    for decl in decls do
      let .code code := decl.value | continue
      code.forM fun node => do
        let .let d _ := node | return
        let .fap name _ := d.value | return
        modify (·.insert name)
  let used := (collect.run {}).2
  evaluation.functions.entries.filterMap fun info => do
    guard (used.contains info.signature.name)
    guard (!CountedRoute.possibleTarget decls info.signature.name)
    importOf? info

/-- Quote the declarations alone. No term referring to a source operation
or C postcondition is accepted from the search. -/
private def declareImports (hooks : Module.Hooks) (ns : Name) (items : List OpenCalls.Import) :
    TermElabM Expr := do
  let specs ← mkListLit (mkConst ``OpenCalls.Import) <| items.map fun item =>
    mkAppN (mkConst ``OpenCalls.Import.mk) #[toExpr item.name, toExpr item.symbol,
      toExpr item.dropped, toExpr item.arguments, toExpr item.result, toExpr item.scalar,
      toExpr item.unprototyped]
  let name := ns ++ `imports
  hooks.addDefinition name (mkConst ``OpenCalls.Imports)
    (mkApp2 (mkConst ``OpenCalls.checked) specs RunCheck.trueRefl)
    "The exact external prototypes and erased arguments required by this file."
  return mkConst name

/-- Verify declarations, bodies, callbacks and the installed environment
before introducing the agreement hypothesis for the imported operations. -/
private def publishOpen (p : Prepared) (hooks : Module.Hooks) (ctx : Module.Context)
    (ns : Name) (i : Expr) : TermElabM Expr := do
  let input := p.first
  let program := mkApp (mkConst ``Closing.Input.program) input
  let need := mkApp2 (mkConst ``CheckedTable.File.need) input p.file
  let switches := CountedRoute.needsOf ctx.evaluation p.targets.selected.plan.bodies
  let form := if switches.scalars then CountedRoute.ScalarForm.filled else .unread
  let stores := CountedRoute.usesCheckedStore p.targets.selected.plan.bodies
  let ordinary ← p.ordinaryEntries stores
  let defined ← p.addDefinedAt hooks ctx ns stores
  let implType ← mkArrow p.opType (mkConst ``OpenCalls.Implementation)
  withLocalDeclD `gives Answers.typeE fun gives =>
  withLocalDeclD `origin (mkConst ``BlockAllocation) fun origin =>
  withLocalDeclD `impl implType fun impl => do
    let table := mkApp2 (mkConst ``OpenCalls.Imports.table) i impl
    let entries := mkApp2 (mkConst ``OpenCalls.Imports.entries) i impl
    let count ← mkAppM ``List.length #[mkApp (mkConst ``OpenCalls.Imports.items) i]
    let ops := mkApp (mkConst ``List.finRange) count
    let all := mkApp (mkConst ``List.mem_finRange) count
    let outside := mkApp2 (mkConst ``OpenCalls.Imports.not_builtin) i impl
    let layout ← p.addLayout hooks ns #[impl] table ops all outside
    let bindings := mkApp (mkConst ``OpenCalls.Imports.bindings) i
    let bodies ← p.addBodies hooks ns #[impl] table bindings
    let links := mkApp3 (mkConst ``OpenCalls.Imports.linked_of_check) i program RunCheck.trueRefl
    let externs := mkApp (mkConst ``Source.Model.Externs.tables) gives
    let asked ← mkAppM ``HAppend.hAppend #[ordinary, entries]
    Answers.withRuntime program externs asked fun rt => do
      let (tables, map) ← p.headerProofAt .ordinary stores rt gives defined
      let maps ← mkLambdaFVars #[gives, impl, rt.base, rt.proof] (← mkAppM ``And.intro #[tables, map])
      let file := #[input, p.file, input, ordinary, i, toExpr stores]
      let proof := mkAppN (mkConst ``OpenCalls.Verified.mk)
        (file ++ #[RunCheck.trueRefl, layout, bodies, links, maps, ← p.firstMem, ← p.lookup])
      let checked := ns ++ `verified
      discard <| hooks.addTheorem checked (mkAppN (mkConst ``OpenCalls.Verified) file) proof
        "Every body checks for every provider with these exact external prototypes."
      let valueType ← mkArrow (mkConst ``Name) (mkConst ``SourceValue)
      let codeType ← mkArrow (mkConst ``Name) (mkConst ``Value)
      let obligation := mkApp3 (mkConst ``OpenCalls.Imports.Agreement) i origin impl
      withLocalDeclD `agree obligation fun agree =>
      withLocalDeclD `value valueType fun value => do
        let cells := mkApp3 (mkConst ``CheckedTable.File.TypedCells) input p.file value
        let some typedType ← unfoldDefinition? cells | throwError "expected the recorded once cells"
        withLocalDeclD `typed typedType fun typed =>
        withLocalDeclD `codes codeType fun codes => do
          let warm := mkApp3 (mkConst ``CheckedTable.File.warm) input p.file value
          let (held, premise) := form.premise need program warm
          let args := #[input, p.file, input, i, origin, impl, value, codes, ordinary, gives,
            rt.base, held.beta #[codes], toExpr stores, mkConst checked, agree, rt.proof, typed, premise.beta #[codes]]
          let term := if switches.closures then
              mkAppN (mkConst ``OpenCalls.Verified.reachedWithCallbacks) args
            else mkAppN (mkConst ``OpenCalls.Verified.reached) (args.push CountedRoute.falseE)
          let body ← mkLambdaFVars #[gives, origin, impl, agree, rt.base, rt.proof, value, typed, codes] term
          let name := ns ++ `refines
          discard <| hooks.addTheorem name (← inferType body) body
            "Each terminating optimized call has a matching C run given a proof for each import."
          return mkConst name

/-- Check a whole selected file against the same finite import table. -/
def checkOpen (items : List OpenCalls.Import) (hooks : Module.Hooks) (ctx : Module.Context)
    (ns : Name) (recording : Recording) (input : Expr) : TermElabM Expr := do
  let i ← declareImports hooks ns items
  let index := mkApp (mkConst ``OpenCalls.Imports.Index) i
  let first :: rest := items | throwError "empty import table"
  let numbered := first.name :: rest.map (·.name)
  let op? (name : Name) := (numbered.finIdxOf? name).map fun op =>
    toExpr (show Fin ((rest.map OpenCalls.Import.name).length + 1) from op)
  let p ← prepare hooks ctx ns recording input index op? id false
  publishOpen p hooks ctx ns i

end CertiLean.Tactic.Certify.TableRoute

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.OnceObjectCases
import CertiLean.Tactic.Certify.OnceInitObjectNested

/-!
# Object once reads in the arms of byte `cases`, in certify

A body that is a tree of `cases` on byte locals whose leaves start with object once reads of
closed terms built from constructors or small `Int` literals, with no other once read, gets the
claim `f.certified.refines_initial_nested` (`EndToEnd.OnceObjectNestedRefines` at depth 1): the
object claim of the body from the initial memory of the program, at every stored value whose
values at the cells are objects of their IR types, with no other premise. A body with no `cases`
is a tree of one leaf: several object once reads at its head, then a body with no once read.

* `Once.casesShape`: the tree of `cases` of a body, with the reads and the rest of each leaf.
* `Once.casesTreeE`: the proof of `ByteCasesTree` of such a tree.
* `Once.addObjectCasesClaim`: the claim, by
  `Closing.Input.CalleeEntryReady.onceObjectInitCasesNestedRefines`.

These hold for every C definition that the call route and the body validation take; the pinned
test is an example.
-/

namespace CertiLean.Tactic.Certify

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- A tree of `cases` on byte locals. A leaf is a body `codeE` whose object once reads at its head
are `reads` (each with its `let`), before the body `nextE`. A node is a `cases` with the implicit
arguments `parts` of `ByteCasesTree.scalarIf` (`switch = false`) or `ByteCasesTree.scalarSwitch`
(the type name, the result type, the discriminant and the list of alternatives), and the tree of
each alternative. -/
inductive Once.CasesShape where
  | leaf (codeE : Expr) (reads : List (Once.Read × Expr)) (nextE : Expr)
  | node (switch : Bool) (parts : Array Expr) (arms : List (Expr × Once.CasesShape))

/-- The object once reads of the leaves of the tree `shape`, in order. -/
partial def Once.CasesShape.reads : Once.CasesShape → List (Once.Read × Expr)
  | .leaf _ reads _ => reads
  | .node _ _ arms => arms.flatMap fun (_, arm) => arm.reads

/-- The elements of the list `listE`, by kernel reduction. -/
partial def Once.listElements (listE : Expr) : MetaM (List Expr) := do
  let head ← Body.kernelWhnf listE
  match head.getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, element, rest]) => return element :: (← Once.listElements rest)
  | _ => throwError "no list literal{indentExpr listE}"

/-- The tree of `cases` of the body `code`, whose expression is `codeE`: at a `cases`, its parts
by kernel reduction and the tree of each alternative; at any other node a leaf, with the object
once reads at its head (`Once.headObjectReads`), after which the body reads no once cell
(`Once.codeReads`), else an error. -/
partial def Once.casesShape (functions : Resolve.FunctionTable) (code : Code .impure)
    (codeE : Expr) : MetaM Once.CasesShape := do
  match code with
  | .cases cases =>
      let head ← Body.kernelWhnf codeE
      let (``Code.cases, #[_, casesE]) := head.getAppFnArgs
        | throwError "no cases{indentExpr head}"
      let casesHead ← Body.kernelWhnf casesE
      let (``Cases.mk, #[_, typeNameE, resultTypeE, discriminantE, alternativesE]) :=
          casesHead.getAppFnArgs
        | throwError "no cases{indentExpr casesHead}"
      let array ← Body.kernelWhnf alternativesE
      let (``Array.mk, #[_, listE]) := array.getAppFnArgs
        | throwError "no array of alternatives{indentExpr array}"
      let elements ← Once.listElements listE
      unless elements.length == cases.alts.size do
        throwError "the alternatives of the cases do not match their expression"
      let arms ← (cases.alts.toList.zip elements).mapM fun (alternative, alternativeE) => do
        let armE := mkApp2 (mkConst ``Alt.getCode) (mkConst ``Purity.impure) alternativeE
        return (alternativeE, ← Once.casesShape functions alternative.getCode armE)
      return .node (SemanticBridge.caseAlternativesUseSwitch cases.alts.toList)
        #[typeNameE, resultTypeE, discriminantE, listE] arms
  | _ =>
      let (reads, rest, nextE) ← Once.headObjectReads functions code codeE
      unless (Once.codeReads functions rest).isEmpty do
        throwError "a leaf of the cases reads a once cell after its head"
      return .leaf codeE reads nextE

/-- The proof of `ByteCasesTree contextE leafE` at the tree `shape`: the proof of each leaf by
`leafProof` (at its body, its reads and the body after them), the discriminant's type, the route
of the alternatives and, at a `switch`, the lookup of the discriminant's type and its emission as
`uint8_t` by `Eq.refl`, for the kernel to check by evaluation. -/
partial def Once.casesTreeE (contextE leafE : Expr)
    (leafProof : Expr → List (Once.Read × Expr) → Expr → MetaM Expr) :
    Once.CasesShape → MetaM Expr
  | .leaf codeE reads nextE => do
      return mkAppN (mkConst ``ByteCasesTree.leaf)
        #[contextE, leafE, codeE, ← leafProof codeE reads nextE]
  | .node switch parts arms => do
      let armsProof (head : Expr) (arguments : Array Expr) : MetaM Expr := do
        Once.forallMemOf (← Once.nextBinder head arguments)
          (← arms.mapM fun (alternativeE, arm) => do
            return (alternativeE, ← Once.casesTreeE contextE leafE leafProof arm))
      let (head, count) ← if switch then do
          let found ← Body.kernelWhnf
            (mkApp2 (mkConst ``Direct.Context.localType) contextE parts[2]!)
          let (``Option.some, #[_, typeE]) := found.getAppFnArgs
            | throwError "no type of the discriminant{indentExpr found}"
          pure (mkAppN (mkConst ``ByteCasesTree.scalarSwitch)
            (#[contextE, leafE] ++ parts ++ #[typeE]), 3)
        else pure (mkAppN (mkConst ``ByteCasesTree.scalarIf) (#[contextE, leafE] ++ parts), 2)
      let mut arguments := #[]
      for _ in [0:count] do
        arguments := arguments.push (← mkEqRefl (← Once.nextBinder head arguments).appArg!)
      return mkAppN head (arguments.push (← armsProof head arguments))

/-- The docstring of the claim `f.certified.refines_initial_nested` of `f` at a tree of `cases`
whose leaves read the object once cells `cells`. -/
def Once.refinesObjectCasesDoc (ns f : Name) (cells : List Name) : String :=
  s!"The object claim of `{f}` from the initial memory of the program with no premise left \
    (`EndToEnd.OnceObjectNestedRefines`): at every map of names to source values whose values at \
    {Once.namesText cells} are objects of their IR types, the program has an initial memory in \
    which their once cells are cold or warm with every source cell empty, and the Clight \
    function `{ns ++ `cases ++ `input}` refines the impure LCNF body of `{f}` at the runtime of \
    depth 1 (`EndToEnd.OnceCellsCallRefinesAt`). The body is a tree of `cases` on byte locals \
    whose leaves start with object once reads of {Once.namesText cells}; the initializer of each \
    is certified by the call route \
    (`Closing.Input.CalleeEntryReady.onceObjectInitCasesNestedRefines`)."

/-- The claim `ns.refines_initial_nested` of the function `f` of the evaluation `evaluation` (of
the record `recordE` under the configuration `configName`, the evaluation `evaluationE`, its facts
`validE` and checks `checksE`), whose body is a tree of `cases` on byte locals (`Once.casesShape`,
a single leaf at a body with no `cases`)
whose leaves start with object once reads of distinct closed terms `cᵢ` built from constructors
or small `Int` literals, with no other once read. Each `cᵢ` takes `Once.objectLeaf` under
`ns.cases.init.<cᵢ>`; `f` the declarations `ns.cases.input`, `ns.cases.ready`, `ns.cases.links`
and `ns.cases.linked` of the call route, the body after the reads of each leaf certified at
`EndToEnd.onceColdDispatcher` (`Once.bodyReady`), the tree by `Once.casesTreeE`, then
`Closing.Input.CalleeEntryReady.onceObjectInitCasesNestedRefines`. The lookups, the shapes, the
checks of the bodies and the separation of the cells are checked by the kernel (`Eq.refl`,
`decide`). The kernel's cost of the theorems, or the zero cost, with the environment of before,
when the body is no such tree, a step fails, an error, a runtime one included, stops the attempt
(the trace class `CertiLean.kernel` prints the reason) or half of the heartbeats are spent; the
attempt runs with half of the heartbeats left. -/
def Once.addObjectCasesClaim (configName : Name) (evaluation : Evaluation)
    (recordE evaluationE validE checksE : Expr) (ns f : Name) : Elab.Term.TermElabM KernelCost := do
  let env ← getEnv
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f) | return {}
  let some definition := evaluation.definitions[index]? | return {}
  let .code code := definition.declaration.value | return {}
  let reads := Once.codeReads evaluation.functions code
  if reads.isEmpty || reads.any (·.once != OnceHeaderClight.onceName) then return {}
  let context ← readThe Core.Context
  let now ← IO.getNumHeartbeats
  let used := now - context.initHeartbeats
  if context.maxHeartbeats != 0 && 2 * used > context.maxHeartbeats then return {}
  let bounded (ctx : Core.Context) : Core.Context :=
    if ctx.maxHeartbeats == 0 then ctx
    else { ctx with initHeartbeats := now, maxHeartbeats := (ctx.maxHeartbeats - used) / 2 }
  let attempt : Elab.Term.TermElabM KernelCost := do
    let mut kernel : KernelCost := {}
    let add (total cost : KernelCost) : KernelCost :=
      { heartbeats := total.heartbeats + cost.heartbeats,
        milliseconds := total.milliseconds + cost.milliseconds }
    let scope := ns ++ `cases
    let inline := configName == ``Config.lp64InlineClosure
    let (bits, bitsEq) ← Quote.unquoteSourceIdentifiers (← getConstInfo (ns ++ `evaluation)).value!
    -- The input of the call route at `f` and its facts.
    let inputE := mkConst (scope ++ `input)
    addDefinition (scope ++ `input) (mkConst ``Closing.Input)
      (← callsInputOf recordE evaluationE validE checksE index inline)
      s!"The input of the call route at the C definition of `{f}`."
    let programE := mkApp (mkConst ``Closing.Input.program) inputE
    let readyE := mkConst (scope ++ `ready)
    kernel := add kernel <| ← addTheorem (scope ++ `ready)
      (mkApp (mkConst ``Closing.Input.LineCalleeReady) inputE)
      (mkAppN (mkConst ``Closing.Input.of_lineCalleeCheck_of_evaluation_eq)
        #[inputE, bits, bitsEq,
          mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)])
      s!"The facts of the line callee route at `{scope ++ `input}`, by the kernel's check."
    -- The tree and its reads, which read distinct closed terms.
    let codeE := mkApp (mkConst ``Closing.Input.code) inputE
    let shape ← Once.casesShape evaluation.functions code codeE
    let leafReads := shape.reads
    let names := leafReads.map (·.1.name)
    if names.isEmpty then throwError "the leaves of the cases of {f} read no object once cell"
    unless names.eraseDups.length == names.length do
      throwError "two leaves of the cases of {f} read the once cell of one closed term"
    -- The initializers of the closed terms.
    let mut leafData : Array Once.ObjectLeaf := #[]
    for (read, _) in leafReads do
      let some readIndex := evaluation.definitions.findIdx? (·.declaration.name == read.name)
        | throwError "no C definition of {read.name}"
      let (data, cost) ← Once.objectLeaf read.name
        (scope ++ `init ++ .mkSimple (read.name.componentsRev.head?.map toString |>.getD ""))
        configName evaluation readIndex recordE evaluationE validE checksE bits bitsEq
        (Once.typeE read)
      kernel := add kernel cost
      leafData := leafData.push data
    -- The header links of the body.
    let headers ← Calls.lineHeaders evaluation index inputE
    let (linksE, linkedE) ← Calls.headerLinks headers
    let linksName := scope ++ `links
    addDefinition linksName (mkApp (mkConst ``List [0]) Calls.linkType) linksE
      s!"The functions of `lean.h` that the body of `{f}` calls, with their Clight functions."
    let linked := Calls.externLinked headers (mkConst linksName) linkedE
    kernel := add kernel <| ← addTheorem (scope ++ `linked) (← inferType linked) linked
      s!"Each link of `{linksName}` is the function of its row of the header table."
    let functionsE ← Statics.linkedFunctionsExpr (mkConst linksName)
    let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
      #[none, none, none, none, none, none, none, none,
        mkApp (mkConst ``Closing.Input.programCertificate) inputE]
    let headerCalls : Statics.HeaderCalls :=
      { links := mkConst linksName, linked := mkConst (scope ++ `linked), functions := functionsE,
        targets := headers.map (·.target programE functionsE namesNodupE),
        names := (headers.map fun header => some header.row.function).toArray }
    let declarations ← mkListLit
      (mkApp (mkConst ``Lean.Compiler.LCNF.Decl) (mkConst ``Lean.Compiler.LCNF.Purity.impure))
      [mkApp (mkConst ``Closing.Input.declaration) inputE]
    let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) declarations
    let primitivesE := mkApp2 (mkConst ``CertiLean.Runtime.Primitives.withPartialApply)
      (mkConst ``CertiLean.Source.Model.prims) globalsE
    let entryReadyE := mkApp2 (mkConst ``Closing.Input.LineCalleeReady.toCalleeEntryReady)
      inputE readyE
    let calleeBodyE := mkApp2 (mkConst ``Closing.Input.LineCalleeReady.calleeBody) inputE readyE
    let runtimeE := mkApp2 (mkConst ``EndToEnd.onceColdDispatcherAt) programE (mkNatLit 1)
    let calleeE := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.callee)
      #[inputE, entryReadyE, calleeBodyE, programE, runtimeE, ← Module.sameInputE inputE programE]
    let profileE ← Once.profileInline inputE (mkApp3
      (mkConst ``CompCert.V318.Concrete.Runtime.BodyProfile.onceColdAt) programE (mkNatLit 1)
      globalsE)
    -- The reads `Closing.Input.ObjectColdRead.mk`, each with the function of its initializer.
    let idsE := mkApp2 (mkConst ``EndToEnd.lp64OnceIds) (toExpr OnceHeaderClight.onceName)
      (toExpr OnceHeaderClight.onceColdName)
    let definitionType := mkConst ``Clight.GlobDef
    let defined := mkApp2 (mkConst ``Eq.refl [Level.one])
      (mkApp (mkConst ``Option [.zero]) definitionType)
      (mkApp2 (mkConst ``Option.some [.zero]) definitionType
        (mkApp (mkConst ``Clight.GlobDef.function) (mkApp (mkConst ``Clight.Fundef.internal)
          (mkApp (mkConst ``OnceHeaderClight.clight1Function) idsE))))
    let mut readTerms : Array Expr := #[]
    let mut proofs : Array Once.ReadProofs := #[]
    for (read, letE) in leafReads, data in leafData do
      let p ← Once.readProofs inputE letE read
      let slotLowering ← Once.okRefl
        (mkApp2 (mkConst ``ToClight.ofType) (mkConst ``LP64ClightContext.context)
          (toExpr read.surface))
        (mkApp (mkConst ``OnceHeaderClight.objectPointerType) idsE)
      let partialE := mkAppN (mkConst ``Closing.Input.ObjectColdRead.mk)
        #[inputE, letE, toExpr read.name, toExpr read.surface, p.slot, p.cell, p.init,
          data.function, p.checked, p.surfaceEmission, slotLowering, defined]
      let definedType := (← whnfR (← inferType partialE)).bindingDomain!
      readTerms := readTerms.push (mkApp partialE (← mkEqRefl definedType.appArg!))
      proofs := proofs.push p
    let readType := mkApp (mkConst ``Closing.Input.ObjectColdRead) inputE
    let readsE ← mkListLit readType readTerms.toList
    let termOf (name : Name) : MetaM (Nat × Expr) := do
      let some i := names.findIdx? (· == name) | throwError "no read {name}"
      return (i, readTerms[i]!)
    -- The leaves: their reads among the reads, apart, and the body after them certified.
    let cellEntry := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name)
      (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Clight.Ident) (mkConst ``Clight.Ident))
    let innerE := Expr.lam `read readType (mkApp (mkConst ``List.nil [.zero]) cellEntry) .default
    let leafE := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.ObjectReadsLeaf)
      #[inputE, entryReadyE, calleeBodyE, mkConst linksName, mkNatLit 0, readsE, innerE]
    let leafProof (codeE : Expr) (reads : List (Once.Read × Expr)) (nextE : Expr) :
        MetaM Expr := do
      let goal ← whnfD (mkApp leafE codeE)
      let #[α, p] := goal.getAppArgs | throwError "no existential{indentExpr goal}"
      let terms ← reads.mapM fun (read, _) => termOf read.name
      let leafReadsE ← mkListLit readType (terms.map (·.2))
      let inner ← whnfR (p.beta #[leafReadsE])
      let #[β, q] := inner.getAppArgs | throwError "no existential{indentExpr inner}"
      let body := q.beta #[nextE]
      let some (shapeType, rest) := body.and? | throwError "no conjunction{indentExpr body}"
      let some (memberType, rest') := rest.and? | throwError "no conjunction{indentExpr rest}"
      let some (apartType, readyType) := rest'.and? | throwError "no conjunction{indentExpr rest'}"
      let shapeProof ← mkEqRefl shapeType.appFn!.appArg!
      let memberProof ← Once.forallMemOf memberType (← terms.mapM fun (i, term) => do
        return (term, ← Module.memAt readType readTerms.toList i))
      let apartProof ← mkDecideProof (← Core.betaReduce apartType)
      let (_, readyProof, _) ← Once.bodyReady
        (mkApp (mkConst ``Closing.Input.programCertificate) inputE) programE runtimeE declarations
        primitivesE calleeE profileE inputE (← Once.cellsE []) nextE [] (some headerCalls)
      let both := mkApp4 (mkConst ``And.intro) apartType readyType apartProof readyProof
      let both := mkApp4 (mkConst ``And.intro) memberType rest' memberProof both
      let both := mkApp4 (mkConst ``And.intro) shapeType rest shapeProof both
      let witness := mkApp4 (mkConst ``Exists.intro [← getLevel β]) β q nextE both
      return mkApp4 (mkConst ``Exists.intro [← getLevel α]) α p leafReadsE witness
    let treeE ← Once.casesTreeE (mkApp (mkConst ``Closing.Input.directContext) inputE) leafE
      leafProof shape
    -- The claim.
    let runType ← Once.runType
    let runEntry := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name) runType
    let runsE ← mkListLit runEntry (leafData.toList.map fun data =>
      mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Name) runType (toExpr data.name)
        data.run)
    let readNameE (read : Expr) : Expr :=
      mkApp2 (mkConst ``Closing.Input.ObjectColdRead.name) inputE read
    let initRunE ← withLocalDeclD `read readType fun read => do
      mkLambdaFVars #[read] (← Once.byNameE (readNameE read) runType
        (leafData.toList.map fun data => (data.name, data.run)))
    let head := mkConst ``Closing.Input.CalleeEntryReady.onceObjectInitCasesNestedRefines
    let mut arguments := #[inputE, entryReadyE, calleeBodyE, mkConst linksName,
      mkConst (scope ++ `linked), readsE, treeE]
    arguments := arguments.push (← Once.forallMemRefl (← Once.nextBinder head arguments)
      readTerms.toList)
    arguments := arguments.push runsE
    arguments := arguments.push (← mkEqRefl (← Once.nextBinder head arguments).appArg!)
    arguments := arguments.push initRunE
    arguments := arguments.push (← Once.forallMemRefl (← Once.nextBinder head arguments)
      readTerms.toList)
    arguments := arguments.push (← Once.forallMemOf (← Once.nextBinder head arguments)
      (readTerms.toList.zip (leafData.toList.map (·.refines))))
    arguments := arguments.push
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    let proof := mkAppN head arguments
    -- The statement, at the list literals of the IR types and of the cells.
    let typeEntry := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name) (mkConst ``Lean.Expr)
    let typesE ← mkListLit typeEntry (leafReads.map fun (read, _) =>
      mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Name) (mkConst ``Lean.Expr)
        (toExpr read.name) (Once.typeE read))
    let identifierType := mkConst ``Clight.Ident
    let pairType := mkApp2 (mkConst ``Prod [.zero, .zero]) identifierType identifierType
    let tableE ← mkListLit cellEntry ((leafReads.zip proofs.toList).map fun ((read, _), p) =>
      mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Name) pairType (toExpr read.name)
        (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) identifierType identifierType p.slot p.cell))
    let valueType ← mkArrow (mkConst ``Name) (mkConst ``CertiLean.Runtime.Value)
    let initsLam ← withLocalDeclD `value valueType fun value =>
      withLocalDeclD `name (mkConst ``Name) fun name => do
        mkLambdaFVars #[value, name] (← mkAppM ``List.lookup #[name, runsE])
    let statement := mkAppN (mkConst ``OnceObjectNestedRefines)
      #[programE, mkNatLit 1, typesE, tableE, tableE, initsLam,
        mkApp (mkConst ``Closing.Input.function) inputE,
        mkApp (mkConst ``Closing.Input.declaration) inputE, codeE]
    let claimKernel ← addTheorem (ns ++ `refines_initial_nested) statement proof
      (Once.refinesObjectCasesDoc ns f names)
    return add kernel claimKernel
  tryCatchRuntimeEx (withTheReader Core.Context bounded attempt) fun e => do
    setEnv env
    trace[CertiLean.kernel] "no {ns ++ `refines_initial_nested} at the cases: {e.toMessageData}"
    return {}

end CertiLean.Tactic.Certify

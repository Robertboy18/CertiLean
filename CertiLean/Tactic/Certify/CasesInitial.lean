/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.OnceObjectCases
import CertiLean.Tactic.Certify.OnceInitObjectNested

/-!
# Once reads in the arms of byte `cases`, in certify

A body that is a tree of `cases` on byte locals whose leaves start with object once reads of
closed terms built from constructors or small `Int` literals, with no other once read, gets the
claim `f.certified.refines_initial_nested` (`EndToEnd.OnceObjectNestedRefines` at depth 1): the
object claim of the body from the initial memory of the program, at every stored value whose
values at the cells are objects of their IR types, with no other premise. A body with no `cases`
is a tree of one leaf: several object once reads at its head, then a body with no once read.
A body that is such a tree whose leaves start with scalar once reads of closed terms whose
initializers the call route certifies gets the claim `f.certified.refines_initial_closed`
(`EndToEnd.OnceInitialRefines` with no premise): the claim of the body from the initial memory of
the program at the stored value of each closed term, the scalar of its Lean meaning.
Different branches may read the same cell. Each read has its own local binding and membership
proof, while all occurrences of a cell share the proof of its initializer.

* `Once.casesShape`: the tree of `cases` of a body, with the reads and the rest of each leaf.
* `Once.casesTreeE`: the proof of `ByteCasesTree` of such a tree.
* `Once.casesRoute` and `Once.casesLeafProof`: the facts of the call route at the body and the
  proof of a leaf of the tree.
* `Once.objectCasesClaim`: the claim at object once reads, by
  `Closing.Input.CalleeEntryReady.onceObjectInitCasesNestedRefines`.
* `Once.scalarCasesClaim`: the claim at scalar once reads, by
  `Closing.Input.CalleeEntryReady.onceColdCasesCallRefines` and
  `OnceColdCallRefines.initial_of_reads`, with the premise `OnceInitRefines` of each initializer
  by `Once.closedInitRefines`.
* `Once.addCasesClaim`: the attempt at either claim.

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

/-- A tree of `cases` on byte locals. A leaf is a body `codeE` whose once reads at its head are
`reads` (each with its `let`), before the body `nextE`. A node is a `cases` with the implicit
arguments `parts` of `ByteCasesTree.scalarIf` (`switch = false`) or `ByteCasesTree.scalarSwitch`
(the type name, the result type, the discriminant and the list of alternatives), and the tree of
each alternative. -/
inductive Once.CasesShape where
  | leaf (codeE : Expr) (reads : List (Once.Read × Expr)) (nextE : Expr)
  | node (switch : Bool) (parts : Array Expr) (arms : List (Expr × Once.CasesShape))

/-- The once reads of the leaves of the tree `shape`, in order. -/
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
by kernel reduction and the tree of each alternative; at any other node a leaf, with the once
reads at its head and the rest of the body by `leafReads` (`Once.headObjectReads` for object once
reads), after which the body reads no once cell (`Once.codeReads`), else an error. -/
partial def Once.casesShape (functions : Resolve.FunctionTable)
    (leafReads : Code .impure → Expr → MetaM (List (Once.Read × Expr) × Code .impure × Expr))
    (code : Code .impure) (codeE : Expr) : MetaM Once.CasesShape := do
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
        return (alternativeE, ← Once.casesShape functions leafReads alternative.getCode armE)
      return .node (SemanticBridge.caseAlternativesUseSwitch cases.alts.toList)
        #[typeNameE, resultTypeE, discriminantE, listE] arms
  | _ =>
      let (reads, rest, nextE) ← leafReads code codeE
      unless (Once.codeReads functions rest).isEmpty do
        throwError "a leaf of the cases reads a once cell after its head"
      return .leaf codeE reads nextE

/-- The scalar once reads at the head of the body `code`, whose expression is `codeE`, each with
its `let` (`Once.headReads`, without their kinds), and the rest of the body and its expression. -/
def Once.headScalarReads (functions : Resolve.FunctionTable) (code : Code .impure)
    (codeE : Expr) : MetaM (List (Once.Read × Expr) × Code .impure × Expr) := do
  let (chain, rest, nextE) ← Once.headReads functions code codeE
  return (chain.map fun (read, _, letE) => (read, letE), rest, nextE)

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

/-- The facts of the call route at the C definition of a function for a claim at a tree of
`cases`: the input `inputE` of the route and its program `programE`, the entry facts
`entryReadyE` and body facts `calleeBodyE` of the line callee route, the header links of the body
(the definition `linksName`, the theorem `linkedName` and the header calls `headerCalls`), the list
`declarations` of its declaration, the global information `globalsE` and the primitives
`primitivesE` of it, the source identifiers `bits` of the evaluation with their equation `bitsEq`,
and the kernel's cost of the theorems. -/
structure Once.CasesRoute where
  inputE : Expr
  programE : Expr
  entryReadyE : Expr
  calleeBodyE : Expr
  linksName : Name
  linkedName : Name
  headerCalls : Statics.HeaderCalls
  declarations : Expr
  globalsE : Expr
  primitivesE : Expr
  bits : Expr
  bitsEq : Expr
  kernel : KernelCost

/-- The sum of two kernel costs. -/
def Once.addCost (total cost : KernelCost) : KernelCost :=
  { heartbeats := total.heartbeats + cost.heartbeats,
    milliseconds := total.milliseconds + cost.milliseconds }

/-- The facts of the call route (`Once.CasesRoute`) at the definition `index` of `evaluation`, the
C definition of `f`, of the record `recordE` under the configuration `configName`, the evaluation
`evaluationE`, its facts `validE` and checks `checksE`, under the names `scope.input`,
`scope.ready`, `scope.links` and `scope.linked`. -/
def Once.casesRoute (configName : Name) (evaluation : Evaluation) (index : Nat)
    (recordE evaluationE validE checksE : Expr) (ns f scope : Name) :
    Elab.Term.TermElabM Once.CasesRoute := do
  let inline := configName == ``Config.lp64InlineClosure
  let (bits, bitsEq) ← Quote.unquoteSourceIdentifiers (← getConstInfo (ns ++ `evaluation)).value!
  let inputE := mkConst (scope ++ `input)
  addDefinition (scope ++ `input) (mkConst ``Closing.Input)
    (← callsInputOf recordE evaluationE validE checksE index inline)
    s!"The input of the call route at the C definition of `{f}`."
  let programE := mkApp (mkConst ``Closing.Input.program) inputE
  let readyE := mkConst (scope ++ `ready)
  let mut kernel ← addTheorem (scope ++ `ready)
    (mkApp (mkConst ``Closing.Input.LineCalleeReady) inputE)
    (mkAppN (mkConst ``Closing.Input.of_lineCalleeCheck_of_evaluation_eq)
      #[inputE, bits, bitsEq,
        mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)])
    s!"The facts of the line callee route at `{scope ++ `input}`, by the kernel's check."
  let headers ← Calls.lineHeaders evaluation index inputE
  let (linksE, linkedE) ← Calls.headerLinks headers
  let linksName := scope ++ `links
  addDefinition linksName (mkApp (mkConst ``List [0]) Calls.linkType) linksE
    s!"The functions of `lean.h` that the body of `{f}` calls, with their Clight functions."
  let linked := Calls.externLinked headers (mkConst linksName) linkedE
  kernel := Once.addCost kernel <| ← addTheorem (scope ++ `linked) (← inferType linked) linked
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
  return { inputE, programE, linksName, headerCalls, declarations, globalsE, primitivesE, bits,
           bitsEq, kernel, linkedName := scope ++ `linked
           entryReadyE := mkApp2 (mkConst ``Closing.Input.LineCalleeReady.toCalleeEntryReady)
             inputE readyE
           calleeBodyE := mkApp2 (mkConst ``Closing.Input.LineCalleeReady.calleeBody) inputE
             readyE }

/-- The proof of a leaf of a tree of `cases` at the route `route`: `leafE codeE` for the leaf
predicate `leafE` (`Closing.Input.CalleeEntryReady.ObjectReadsLeaf` or `ScalarReadsLeaf`, both
an existential of the reads of the leaf and the body after them, then the equation of the body,
the membership of the reads, their separation and the readiness of the body after them), at the
body `codeE` whose once reads at its head are `reads` before the body `nextE`. The reads are the
terms of `readTerms` (of type `readType`) at the positions of their bindings in `bindings`; the
equation is checked by `Eq.refl`, the separation by `decide`, and the body after the reads
certified at the runtime `runtimeE`, the callee `calleeE` and the profile `profileE`
(`Once.bodyReady`, with no cell and the header calls of the route). -/
def Once.casesLeafProof (route : Once.CasesRoute) (runtimeE calleeE profileE leafE readType : Expr)
    (readTerms bindings : List Expr) (codeE : Expr) (reads : List (Once.Read × Expr))
    (nextE : Expr) : MetaM Expr := do
  let goal ← whnfD (mkApp leafE codeE)
  let #[α, p] := goal.getAppArgs | throwError "no existential{indentExpr goal}"
  let terms ← reads.mapM fun (read, binding) => do
    let some i := bindings.findIdx? (· == binding) | throwError "no read {read.name}"
    return (i, readTerms[i]!)
  let leafReadsE ← mkListLit readType (terms.map (·.2))
  let inner ← whnfR (p.beta #[leafReadsE])
  let #[β, q] := inner.getAppArgs | throwError "no existential{indentExpr inner}"
  let body := q.beta #[nextE]
  let some (shapeType, rest) := body.and? | throwError "no conjunction{indentExpr body}"
  let some (memberType, rest') := rest.and? | throwError "no conjunction{indentExpr rest}"
  let some (apartType, readyType) := rest'.and? | throwError "no conjunction{indentExpr rest'}"
  let shapeProof ← mkEqRefl shapeType.appFn!.appArg!
  let memberProof ← Once.forallMemOf memberType (← terms.mapM fun (i, term) => do
    return (term, ← Module.memAt readType readTerms i))
  let apartProof ← mkDecideProof (← Core.betaReduce apartType)
  let (_, readyProof, _) ← Once.bodyReady
    (mkApp (mkConst ``Closing.Input.programCertificate) route.inputE) route.programE runtimeE
    route.declarations route.primitivesE calleeE profileE route.inputE (← Once.cellsE []) nextE []
    (some route.headerCalls)
  let both := mkApp4 (mkConst ``And.intro) apartType readyType apartProof readyProof
  let both := mkApp4 (mkConst ``And.intro) memberType rest' memberProof both
  let both := mkApp4 (mkConst ``And.intro) shapeType rest shapeProof both
  let witness := mkApp4 (mkConst ``Exists.intro [← getLevel β]) β q nextE both
  return mkApp4 (mkConst ``Exists.intro [← getLevel α]) α p leafReadsE witness

/-- The list literal of the cells `(c, slot, cell)` of the reads `reads` with the `ReadProofs`
`proofs` of each. -/
def Once.casesCellsE (reads : List (Once.Read × Expr)) (proofs : List Once.ReadProofs) :
    MetaM Expr := do
  let identifierType := mkConst ``Clight.Ident
  let pairType := mkApp2 (mkConst ``Prod [.zero, .zero]) identifierType identifierType
  let cellEntry := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name) pairType
  mkListLit cellEntry ((reads.zip proofs).map fun ((read, _), p) =>
    mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Name) pairType (toExpr read.name)
      (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) identifierType identifierType p.slot p.cell))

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

/-- The claim `ns.refines_initial_nested` of the function `f` of the evaluation `evaluation` at
the facts `route` of the call route (under the names `scope.*`), whose body `code` is the tree
`shape` of `cases` on byte locals whose leaves start with the object once reads `leafReads` of
closed terms `cᵢ` built from constructors or small `Int` literals, with no other once
read. Each `cᵢ` takes `Once.objectLeaf` under `scope.init.<cᵢ>`; the body after the reads of each
leaf is certified at `EndToEnd.onceColdDispatcherAt` of depth 1 (`Once.casesLeafProof`), the tree
by `Once.casesTreeE`, then `Closing.Input.CalleeEntryReady.onceObjectInitCasesNestedRefines`. The
kernel's cost of the theorems. -/
def Once.objectCasesClaim (configName : Name) (evaluation : Evaluation)
    (recordE evaluationE validE checksE : Expr) (ns f scope : Name) (route : Once.CasesRoute)
    (shape : Once.CasesShape) (leafReads : List (Once.Read × Expr)) :
    Elab.Term.TermElabM KernelCost := do
  let mut kernel := route.kernel
  let inputE := route.inputE
  let programE := route.programE
  let names := (leafReads.map (·.1.name)).eraseDups
  -- The initializers of the closed terms.
  -- Keep the per-read order required by the lookup theorem, even for a shared initializer.
  let mut leafData : Array Once.ObjectLeaf := #[]
  for (read, _) in leafReads do
    if let some data := leafData.find? (·.name == read.name) then
      leafData := leafData.push data
      continue
    let some readIndex := evaluation.definitions.findIdx? (·.declaration.name == read.name)
      | throwError "no C definition of {read.name}"
    let (data, cost) ← Once.objectLeaf read.name
      (scope ++ `init ++ .mkSimple (read.name.componentsRev.head?.map toString |>.getD ""))
      configName evaluation readIndex recordE evaluationE validE checksE route.bits route.bitsEq
      (Once.typeE read)
    kernel := Once.addCost kernel cost
    leafData := leafData.push data
  let runtimeE := mkApp2 (mkConst ``EndToEnd.onceColdDispatcherAt) programE (mkNatLit 1)
  let calleeE := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.callee)
    #[inputE, route.entryReadyE, route.calleeBodyE, programE, runtimeE,
      ← Module.sameInputE inputE programE]
  let profileE ← Once.profileInline inputE (mkApp3
    (mkConst ``CompCert.V318.Concrete.Runtime.BodyProfile.onceColdAt) programE (mkNatLit 1)
    route.globalsE)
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
  -- The leaves: their reads among the reads, apart, and the body after them certified.
  let cellEntry := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name)
    (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Clight.Ident) (mkConst ``Clight.Ident))
  let innerE := Expr.lam `read readType (mkApp (mkConst ``List.nil [.zero]) cellEntry) .default
  let leafE := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.ObjectReadsLeaf)
    #[inputE, route.entryReadyE, route.calleeBodyE, mkConst route.linksName, mkNatLit 0, readsE,
      innerE]
  let treeE ← Once.casesTreeE (mkApp (mkConst ``Closing.Input.directContext) inputE) leafE
    (Once.casesLeafProof route runtimeE calleeE profileE leafE readType readTerms.toList
      (leafReads.map (·.2)))
    shape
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
  let mut arguments := #[inputE, route.entryReadyE, route.calleeBodyE, mkConst route.linksName,
    mkConst route.linkedName, readsE, treeE]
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
  let tableE ← Once.casesCellsE leafReads proofs.toList
  let valueType ← mkArrow (mkConst ``Name) (mkConst ``CertiLean.Runtime.Value)
  let initsLam ← withLocalDeclD `value valueType fun value =>
    withLocalDeclD `name (mkConst ``Name) fun name => do
      mkLambdaFVars #[value, name] (← mkAppM ``List.lookup #[name, runsE])
  let statement := mkAppN (mkConst ``OnceObjectNestedRefines)
    #[programE, mkNatLit 1, typesE, tableE, tableE, initsLam,
      mkApp (mkConst ``Closing.Input.function) inputE,
      mkApp (mkConst ``Closing.Input.declaration) inputE,
      mkApp (mkConst ``Closing.Input.code) inputE]
  let claimKernel ← addTheorem (ns ++ `refines_initial_nested) statement proof
    (Once.refinesObjectCasesDoc ns f names)
  return Once.addCost kernel claimKernel

/-- The docstring of the claim `f.certified.refines_initial_closed` of `f` at a tree of `cases`
whose leaves read the scalar once cells `cells`. -/
def Once.refinesScalarCasesDoc (ns f : Name) (cells : List Name) : String :=
  s!"The claim of `{f}` from the initial memory of the program with no premise left \
    (`EndToEnd.OnceInitialRefines`): the Clight function of `{ns ++ `cases ++ `input}` refines \
    the impure LCNF body of `{f}` from the initial memory of the program, in which the once cells \
    of {Once.namesText cells} are cold or warm with every source cell empty, at the value map of \
    the stored value of each closed term, the scalar of its Lean meaning. The body is a tree of \
    `cases` on byte locals whose leaves start with scalar once reads of {Once.namesText cells} \
    (`Closing.Input.CalleeEntryReady.onceColdCasesCallRefines`, \
    `OnceColdCallRefines.initial_of_reads`); the initializer of each closed term `c` is the C \
    definition `{ns ++ `cases ++ `init}.<c>.certified.function`, which the call route certifies, \
    and `EndToEnd.OnceInitRefines.of_computes_scalar` gives the premise \
    `EndToEnd.OnceInitRefines` of it."

/-- The claim `ns.refines_initial_closed` of the function `f` of the evaluation `evaluation` at
the facts `route` of the call route (under the names `scope.*`), whose body is the tree `shape` of
`cases` on byte locals whose leaves start with the scalar once reads `leafReads` of
closed terms `cᵢ`, with no other once read. Each `cᵢ` takes its stored value, the scalar `sᵢ` of
its Lean meaning, and the premise `OnceInitRefines` of its initializer under `scope.init.<cᵢ>`
(`Once.closedInitRefines`); the reads `Closing.Input.ScalarColdRead.mk` with the lookups of their
initializers by `Eq.refl`; the body after the reads of each leaf is certified at
`EndToEnd.onceColdDispatcher` (`Once.casesLeafProof`), the tree by `Once.casesTreeE`, then
`Closing.Input.CalleeEntryReady.onceColdCasesCallRefines` at the value map of the stored values
(`Once.valueMap`) with the typing proofs `GeneratedValueType.scalar sᵢ`, and
`OnceColdCallRefines.initial_of_reads` with the kernel's check `OnceStatics.cellsDefinedCheck`
(by `Eq.refl true`). The kernel's cost of the theorems. -/
def Once.scalarCasesClaim (spent : IO.Ref (Nat × Array StepCost)) (configName : Name)
    (evaluation : Evaluation) (recordE evaluationE validE checksE : Expr) (ns f scope : Name)
    (route : Once.CasesRoute) (shape : Once.CasesShape) (leafReads : List (Once.Read × Expr)) :
    Elab.Term.TermElabM KernelCost := do
  let inputE := route.inputE
  let programE := route.programE
  let names := (leafReads.map (·.1.name)).eraseDups
  -- The reads `Closing.Input.ScalarColdRead.mk`, each with its stored value and the premise
  -- `OnceInitRefines` of its initializer.
  let mut readTerms : Array Expr := #[]
  let mut proofs : Array Once.ReadProofs := #[]
  let mut values : Array (Name × Expr) := #[]
  let mut typed : Array Expr := #[]
  let mut initRefines : Array Expr := #[]
  let mut cache : NameMap (Expr × Expr × Expr) := {}
  for (read, letE) in leafReads do
    let some kind := Once.scalarKind? read.once | throwError "no scalar once read {read.name}"
    let data ← match cache.find? read.name with
      | some data => pure data
      | none =>
          Once.closedInitRefines spent configName evaluation
            recordE evaluationE validE checksE (scope ++ `init) programE read.name
    cache := cache.insert read.name data
    let (value, initFunctionE, initProof) := data
    unless value.isAppOfArity ``CertiLean.Runtime.Value.scalar 1 do
      throwError "the stored value of {read.name} is no scalar{indentExpr value}"
    let p ← Once.readProofs inputE letE read
    let partialE := mkAppN (mkConst ``Closing.Input.ScalarColdRead.mk)
      #[inputE, letE, toExpr read.name, toExpr kind, toExpr read.valueType, p.slot, p.cell, p.init,
        initFunctionE, p.checked, p.surfaceEmission, p.slotLowering, p.defined]
    let definedType := (← whnfR (← inferType partialE)).bindingDomain!
    readTerms := readTerms.push (mkApp partialE (← mkEqRefl definedType.appArg!))
    proofs := proofs.push p
    values := values.push (read.name, value)
    typed := typed.push (mkApp
      (mkConst ``CertiLean.CompCert.V318.Concrete.Runtime.GeneratedValueType.scalar)
      value.appArg!)
    initRefines := initRefines.push initProof
  let some valueE ← Once.valueMap values.toList | throwError "no once read"
  let readType := mkApp (mkConst ``Closing.Input.ScalarColdRead) inputE
  let readsE ← mkListLit readType readTerms.toList
  -- The leaves: their reads among the reads, apart, and the body after them certified at the
  -- runtime with the cold paths.
  let runtimeE := mkApp (mkConst ``EndToEnd.onceColdDispatcher) programE
  let calleeE := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.callee)
    #[inputE, route.entryReadyE, route.calleeBodyE, programE, runtimeE,
      ← Module.sameInputE inputE programE]
  let profileE ← Once.profileInline inputE (mkApp2
    (mkConst ``CompCert.V318.Concrete.Runtime.BodyProfile.onceCold) programE route.globalsE)
  let leafE := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.ScalarReadsLeaf)
    #[inputE, route.entryReadyE, route.calleeBodyE, mkConst route.linksName, readsE]
  let treeE ← Once.casesTreeE (mkApp (mkConst ``Closing.Input.directContext) inputE) leafE
    (Once.casesLeafProof route runtimeE calleeE profileE leafE readType readTerms.toList
      (leafReads.map (·.2)))
    shape
  -- The cold claim of the tree, then the claim from the initial memory.
  let refl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let head := mkConst ``Closing.Input.CalleeEntryReady.onceColdCasesCallRefines
  let mut arguments := #[inputE, route.entryReadyE, route.calleeBodyE, mkConst route.linksName,
    mkConst route.linkedName, readsE, treeE, refl, valueE]
  let typedE ← Once.forallMemOf (← Once.nextBinder head arguments)
    (readTerms.toList.zip typed.toList)
  arguments := arguments.push typedE
  arguments := arguments.push (← Once.forallMemOf (← Once.nextBinder head arguments)
    (readTerms.toList.zip initRefines.toList))
  let functionE := mkApp (mkConst ``Closing.Input.function) inputE
  let declarationE := mkApp (mkConst ``Closing.Input.declaration) inputE
  let codeE := mkApp (mkConst ``Closing.Input.code) inputE
  let proof := mkAppN (mkConst ``OnceColdCallRefines.initial_of_reads)
    #[inputE, readsE, valueE, functionE, declarationE, codeE, typedE, refl, mkAppN head arguments]
  let statement := mkAppN (mkConst ``OnceInitialRefines)
    #[programE, mkApp2 (mkConst ``OnceStatics.mk) (← Once.casesCellsE leafReads proofs.toList)
      valueE, functionE, declarationE, codeE]
  let claimKernel ← addTheorem (ns ++ `refines_initial_closed) statement proof
    (Once.refinesScalarCasesDoc ns f names)
  return Once.addCost route.kernel claimKernel

/-- The claim with no premise of the function `f` of the evaluation `evaluation` (of the record
`recordE` under the configuration `configName`, the evaluation `evaluationE`, its facts `validE`
and checks `checksE`) whose body is a tree of `cases` on byte locals (`Once.casesShape`, a single
leaf at a body with no `cases`) whose leaves start with once reads of closed terms, with
no other once read: at object once reads (`lean_obj_once`), `Once.objectCasesClaim`, the claim
`ns.refines_initial_nested`; at scalar once reads, `Once.scalarCasesClaim`, the claim
`ns.refines_initial_closed`; both at the facts of the call route under the names `ns.cases.*`
(`Once.casesRoute`). The lookups, the shapes, the checks of the bodies and the separation of the
cells are checked by the kernel (`Eq.refl`, `decide`). The kernel's cost of the theorems, or the
zero cost, with the environment of before, when the body is no such tree, its reads are of both
kinds, a step fails, an error, a runtime one included, stops the attempt (the trace class
`CertiLean.kernel` prints the reason) or half of the heartbeats are spent; the attempt runs with
half of the heartbeats left. -/
def Once.addCasesClaim (spent : IO.Ref (Nat × Array StepCost)) (configName : Name)
    (evaluation : Evaluation) (recordE evaluationE validE checksE : Expr) (ns f : Name) :
    Elab.Term.TermElabM KernelCost := do
  let env ← getEnv
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f) | return {}
  let some definition := evaluation.definitions[index]? | return {}
  let .code code := definition.declaration.value | return {}
  let reads := Once.codeReads evaluation.functions code
  let object := reads.all (·.once == OnceHeaderClight.onceName)
  if reads.isEmpty || !(object || reads.all fun read => (Once.scalarKind? read.once).isSome) then
    return {}
  let context ← readThe Core.Context
  let now ← IO.getNumHeartbeats
  let used := now - context.initHeartbeats
  if context.maxHeartbeats != 0 && 2 * used > context.maxHeartbeats then return {}
  let bounded (ctx : Core.Context) : Core.Context :=
    if ctx.maxHeartbeats == 0 then ctx
    else { ctx with initHeartbeats := now, maxHeartbeats := (ctx.maxHeartbeats - used) / 2 }
  let claimName := ns ++ if object then `refines_initial_nested else `refines_initial_closed
  let attempt : Elab.Term.TermElabM KernelCost := do
    let scope := ns ++ `cases
    let route ← Once.casesRoute configName evaluation index recordE evaluationE validE checksE ns f
      scope
    -- Separation is checked inside each branch by casesLeafProof. Distinct branches
    -- never execute together and may refer to the same cell.
    let codeE := mkApp (mkConst ``Closing.Input.code) route.inputE
    let shape ← Once.casesShape evaluation.functions
      (if object then Once.headObjectReads evaluation.functions
        else Once.headScalarReads evaluation.functions) code codeE
    let leafReads := shape.reads
    if leafReads.isEmpty then throwError "the leaves of the cases of {f} read no once cell"
    if object then
      Once.objectCasesClaim configName evaluation recordE evaluationE validE checksE ns f scope
        route shape leafReads
    else
      Once.scalarCasesClaim spent configName evaluation recordE evaluationE validE checksE ns f
        scope route shape leafReads
  tryCatchRuntimeEx (withTheReader Core.Context bounded attempt) fun e => do
    setEnv env
    trace[CertiLean.kernel] "no {claimName} at the cases: {e.toMessageData}"
    return {}

end CertiLean.Tactic.Certify

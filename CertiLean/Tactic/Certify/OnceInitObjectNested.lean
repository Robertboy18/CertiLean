/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.OnceInitRuns
import CertiLean.EndToEnd.Closing.OnceObjectNested
import CertiLean.Tactic.Certify.OnceInitCalls
import CertiLean.Tactic.Certify.OnceInitObject

/-!
# Object once reads whose initializers read object once cells, in certify

A body that starts with object once reads of closed terms whose bodies are built from
constructors and object once reads of other closed terms (`EndToEnd.constructorsCheck` over
those cells) gets the claim `f.certified.refines_initial_nested`
(`EndToEnd.OnceObjectNestedRefines`): the object claim of the body at the runtime of depth 2 from
the initial memory of the program, at every stored value whose values at the cells are objects
of their IR types, with no other premise.

* `Once.objectLevel`: at a C definition whose body starts with object once reads, the
  declarations `scope.input`, `scope.ready`, `scope.links`, `scope.linked` and `scope.body_ready`
  (the body after the reads certified at `EndToEnd.onceColdDispatcherAt program depth`, under
  `BodyProfile.onceColdAt`), and the reads `Closing.Input.ObjectColdRead`, each with the function
  of its initializer.
* `Once.addObjectNestedClaim`: the leaves (closed terms whose bodies read no cell) by
  `Once.intInitRefines` (a small `Int` literal) or `Once.objectInitRefines` (constructors only),
  with `KeepsReach` of their source runs; each closed term read by the body at depth 1 by
  `Closing.Input.CalleeEntryReady.onceObjectInitRunsCallRefines` (`scope.object_runs`); the body
  at depth 2 by `Closing.Input.CalleeEntryReady.onceObjectNestedCallRefines`; the initial memory by
  `EndToEnd.OnceObjectNestedRefines.of_cellsDefinedCheck`.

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

/-- The type of the binder of `head` after the arguments `arguments`. -/
def Once.nextBinder (head : Expr) (arguments : Array Expr) : MetaM Expr := do
  let .forallE _ domain _ _ ← whnfR (← Meta.instantiateForall (← inferType head) arguments)
    | throwError "no binder after {arguments.size} arguments"
  return domain

/-- The predicate `p` and the element type of a binder `∀ x, x ∈ l → p x`. -/
def Once.memBinder (binder : Expr) : MetaM (Expr × Expr) := do
  let .forallE name type (.forallE _ _ body _) _ := binder
    | throwError "no binder over a list:{indentExpr binder}"
  return (type, .lam name type (body.lowerLooseBVars 1 1) .default)

/-- The proof of the binder `binder`, `∀ x, x ∈ l → p x`, at the list `[a₁, …, aₖ]` of the
elements of `elements` from the proofs of `p aᵢ` (`List.forall_mem_cons`, `List.forall_mem_nil`),
unchecked: the kernel checks each proof at `p aᵢ` and the list at `l`. -/
def Once.forallMemOf (binder : Expr) (elements : List (Expr × Expr)) : MetaM Expr := do
  let (type, p) ← Once.memBinder binder
  let level ← decLevel (← getLevel type)
  let rec go : List (Expr × Expr) → MetaM Expr
    | [] => return mkApp2 (mkConst ``List.forall_mem_nil [level]) type p
    | (element, proof) :: rest => do
        let restList ← mkListLit type (rest.map (·.1))
        let iff := mkApp4 (mkConst ``List.forall_mem_cons [level]) type p element restList
        let some (lhs, rhs) := (← inferType iff).iff? | throwError "no equivalence"
        let restProof ← go rest
        let and := mkApp4 (mkConst ``And.intro) (rhs.appFn!.appArg!) rhs.appArg! proof restProof
        return mkApp4 (mkConst ``Iff.mpr) lhs rhs iff and
  go elements

/-- The proof of the binder `∀ x, x ∈ l → p x` at the elements `elements`, where each `p aᵢ` is an
equation proved by `Eq.refl` of its right side, for the kernel to check by evaluation. -/
def Once.forallMemRefl (binder : Expr) (elements : List Expr) : MetaM Expr := do
  let (_, p) ← Once.memBinder binder
  Once.forallMemOf binder (← elements.mapM fun element => do
    return (element, ← mkEqRefl (← whnfR (p.beta #[element])).appArg!))

/-- The value of type `type` at the name `key`: the value of the first entry of `cases` whose name
is `key`, and the value of the last entry when no other matches (`ite` on the decidable equality
of names). -/
def Once.byNameE (key type : Expr) : List (Name × Expr) → MetaM Expr
  | [] => throwError "no case"
  | [(_, value)] => return value
  | (name, value) :: rest => do
      let condition ← mkEq key (toExpr name)
      let instance_ ← synthInstance (mkApp (mkConst ``Decidable) condition)
      return mkApp5 (mkConst ``ite [← getLevel type]) type condition instance_ value
        (← Once.byNameE key type rest)

/-- The object once reads at the head of the body `code`, whose expression is `codeE`, after the
reads `chain` (`Once.headObjectRead?`): one `let` after the other, each of a closed term that no
earlier read reads, with its `let` by kernel reduction; and the rest of the body and its
expression. -/
partial def Once.headObjectReads (functions : Resolve.FunctionTable) (code : Code .impure)
    (codeE : Expr) (chain : List (Read × Expr) := []) :
    MetaM (List (Read × Expr) × Code .impure × Expr) := do
  let some (read, letE, next, nextE) ← Once.headObjectRead? functions code codeE
    | return (chain, code, codeE)
  if chain.any (·.1.name == read.name) then return (chain, code, codeE)
  Once.headObjectReads functions next nextE (chain ++ [(read, letE)])

/-- The object once reads at the head of the body `code` by name, without their expressions. -/
partial def Once.headObjectNames (functions : Resolve.FunctionTable) (code : Code .impure)
    (names : List Read := []) : List Read :=
  match Once.onceRead? functions code, code with
  | some read, .let _ next =>
      if read.once == OnceHeaderClight.onceName && !names.any (·.name == read.name) then
        Once.headObjectNames functions next (names ++ [read])
      else names
  | _, _ => names

/-- **One level of object once reads.** At the C definition at `index` of `evaluation` (of the
record `recordE`, the evaluation `evaluationE`, its facts `validE` and checks `checksE`, the
source identifiers `bits` with their equation `bitsEq`; `inline` under
`Config.lp64InlineClosure`), whose body starts with object once reads: the declarations
`scope.input`, `scope.ready`, `scope.links`, `scope.linked` and `scope.body_ready` (the body after
the reads at the runtime of depth `depth`), and the reads `Closing.Input.ObjectColdRead.mk`, the
read of a closed term `c` with the initializer `initFunction c` and the definition of that
initializer by `Eq.refl`. It returns the reads with their `Read`, the rest of the body after the
reads and the kernel's cost. An error when the body starts with no object once read or a check
fails. -/
def Once.objectLevel (scope : Name) (evaluation : Evaluation) (index : Nat)
    (recordE evaluationE validE checksE bits bitsEq : Expr) (depth : Nat)
    (initFunction : Name → MetaM Expr) (inline : Bool) :
    Elab.Term.TermElabM (List (Read × Expr) × Expr × KernelCost) := do
  let mut kernel : KernelCost := {}
  let add (total cost : KernelCost) : KernelCost :=
    { heartbeats := total.heartbeats + cost.heartbeats,
      milliseconds := total.milliseconds + cost.milliseconds }
  let some definition := evaluation.definitions[index]? | throwError "no definition {index}"
  let c := definition.declaration.name
  let inputE := mkConst (scope ++ `input)
  addDefinition (scope ++ `input) (mkConst ``Closing.Input)
    (← callsInputOf recordE evaluationE validE checksE index inline)
    s!"The input of the call route at the C definition of `{c}`."
  let programE := mkApp (mkConst ``Closing.Input.program) inputE
  let readyE := mkConst (scope ++ `ready)
  kernel := add kernel <| ← addTheorem (scope ++ `ready)
    (mkApp (mkConst ``Closing.Input.LineCalleeReady) inputE)
    (mkAppN (mkConst ``Closing.Input.of_lineCalleeCheck_of_evaluation_eq)
      #[inputE, bits, bitsEq,
        mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)])
    s!"The facts of the line callee route at `{scope ++ `input}`, by the kernel's check."
  let .code code := definition.declaration.value | throwError "{c} has no body"
  let codeE := mkApp (mkConst ``Closing.Input.code) inputE
  let (chain, _, nextE) ← Once.headObjectReads evaluation.functions code codeE
  if chain.isEmpty then throwError "{c} does not start with an object once read"
  let headers ← Calls.lineHeaders evaluation index inputE
  let (linksE, linkedE) ← Calls.headerLinks headers
  let linksName := scope ++ `links
  addDefinition linksName (mkApp (mkConst ``List [0]) Calls.linkType) linksE
    s!"The functions of `lean.h` that the body of `{c}` calls, with their Clight functions."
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
  let runtimeE := mkApp2 (mkConst ``EndToEnd.onceColdDispatcherAt) programE (mkNatLit depth)
  let calleeE := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.callee)
    #[inputE, entryReadyE, calleeBodyE, programE, runtimeE, ← Module.sameInputE inputE programE]
  let profileE ← Once.profileInline inputE (mkApp3
    (mkConst ``CompCert.V318.Concrete.Runtime.BodyProfile.onceColdAt) programE (mkNatLit depth)
    globalsE)
  let (type, value, _) ← Once.bodyReady
    (mkApp (mkConst ``Closing.Input.programCertificate) inputE) programE runtimeE declarations
    primitivesE calleeE profileE inputE (← Once.cellsE []) nextE [] (some headerCalls)
  kernel := add kernel <| ← addTheorem (scope ++ `body_ready) type value
    s!"The body of `{c}` after its object once reads is certified at the runtime of depth \
      {depth}."
  let idsE := mkApp2 (mkConst ``EndToEnd.lp64OnceIds) (toExpr OnceHeaderClight.onceName)
    (toExpr OnceHeaderClight.onceColdName)
  let definitionType := mkConst ``Clight.GlobDef
  let defined := mkApp2 (mkConst ``Eq.refl [Level.one])
    (mkApp (mkConst ``Option [.zero]) definitionType)
    (mkApp2 (mkConst ``Option.some [.zero]) definitionType
      (mkApp (mkConst ``Clight.GlobDef.function) (mkApp (mkConst ``Clight.Fundef.internal)
        (mkApp (mkConst ``OnceHeaderClight.clight1Function) idsE))))
  let reads ← chain.mapM fun (read, letE) => do
    let p ← Once.readProofs inputE letE read
    let slotLowering ← Once.okRefl
      (mkApp2 (mkConst ``ToClight.ofType) (mkConst ``LP64ClightContext.context)
        (toExpr read.surface))
      (mkApp (mkConst ``OnceHeaderClight.objectPointerType) idsE)
    let partialE := mkAppN (mkConst ``Closing.Input.ObjectColdRead.mk)
      #[inputE, letE, toExpr read.name, toExpr read.surface, p.slot, p.cell, p.init,
        ← initFunction read.name, p.checked, p.surfaceEmission, slotLowering, defined]
    let definedType := (← whnfR (← inferType partialE)).bindingDomain!
    return (read, mkApp partialE (← mkEqRefl definedType.appArg!))
  return (reads, nextE, kernel)

/-- A closed term whose body reads no once cell, the initializer of an object once cell read by the
initializer of another: its name, the IR type of its read, the function of its initializer, the
source runs `ClosedInitRun` of its body, `ObjectInitRefines` of the initializer at them and
`KeepsReach` of them. -/
structure Once.ObjectLeaf where
  name : Name
  type : Expr
  function : Expr
  run : Expr
  refines : Expr
  keeps : Expr

/-- The type of the source runs of an initializer. -/
def Once.runType : MetaM Expr := do
  let stateType := mkConst ``CertiLean.Runtime.State
  mkArrow stateType (← mkArrow stateType
    (← mkArrow (mkConst ``CertiLean.Runtime.Value) (mkSort .zero)))

/-- The leaf `leaf` read at the IR type `type` under `scope`: `ObjectInitRefines` of its
initializer by `Once.intInitRefines` (a small `Int` literal, `Once.intLiteralAt?`, with
`KeepsReach.of_intLiteral`) or `Once.objectInitRefines` (constructors only, with
`ClosedInitRun.keepsReach`), and the kernel's cost. -/
def Once.objectLeaf (leaf scope configName : Name) (evaluation : Evaluation) (index : Nat)
    (recordE evaluationE validE checksE bits bitsEq type : Expr) :
    Elab.Term.TermElabM (Once.ObjectLeaf × KernelCost) := do
  let literal? := Once.intLiteralAt? evaluation index
  let (functionE, runE, refinesE, kernel) ←
    if let some n := literal? then
      Once.intInitRefines leaf scope configName evaluation index recordE evaluationE validE
        checksE type n
    else
      Once.objectInitRefines leaf scope evaluation index recordE evaluationE validE checksE bits
        bitsEq (configName == ``Config.lp64InlineClosure) type
  let #[declarationE, codeE] := runE.getAppArgs | throwError "no source runs of {leaf}"
  let keeps ← if let some n := literal? then do
      let head := mkAppN (mkConst ``KeepsReach.of_intLiteral) #[declarationE, codeE, mkNatLit n]
      let literal ← mkEqRefl (← Once.nextBinder head #[]).appArg!
      let other ← mkDecideProof (← Once.nextBinder head #[literal])
      pure (mkApp2 head literal other)
    else pure (mkAppN (mkConst ``ClosedInitRun.keepsReach) #[declarationE, codeE,
      mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)])
  return ({ name := leaf, type, function := functionE, run := runE, refines := refinesE, keeps },
    kernel)

/-- The docstring of the claim `f.certified.refines_initial_nested` of `f` at an object once read
whose initializers read the object once cells `leaves`. -/
def Once.refinesObjectNestedDoc (ns f : Name) (cells leaves : List Name) : String :=
  s!"The object claim of `{f}` from the initial memory of the program with no premise left \
    (`EndToEnd.OnceObjectNestedRefines`): at every map of names to source values whose values at \
    {Once.namesText (cells ++ leaves)} are objects of their IR types, the program has an initial \
    memory in which their once cells are cold or warm with every source cell empty, and the \
    Clight function `{ns ++ `nested ++ `input}` refines the impure LCNF body of `{f}` at the \
    runtime of depth 2 (`EndToEnd.OnceCellsCallRefinesAt`). The body reads \
    {Once.namesText cells}; the initializer of each is built from constructors and reads of \
    {Once.namesText leaves}, and its claim `{ns ++ `nested ++ `init}.<c>.object_runs` \
    (`Closing.Input.CalleeEntryReady.onceObjectInitRunsCallRefines`) holds at depth 1; the \
    initializers of those are certified by the call route."

/-- The claim `ns.refines_initial_nested` of the function `f` of the evaluation `evaluation` (of
the record `recordE` under the configuration `configName`, the evaluation `evaluationE`, its facts
`validE` and checks `checksE`), whose body starts with object once reads of closed terms `cᵢ`
whose bodies start with object once reads of closed terms `lⱼ` that read no once cell. Each leaf
`lⱼ` takes `Once.objectLeaf` under `ns.nested.init.<lⱼ>`; each `cᵢ` the declarations of
`Once.objectLevel` at depth 1 under `ns.nested.init.<cᵢ>` and the claim
`ns.nested.init.<cᵢ>.object_runs` (`onceObjectInitRunsCallRefines` at depth 0, with the
initializers of the leaves by `InitRunsWith.of_objectInitRefines` and the facts of their runs by
`KeepsReach.objectFacts`); `f` those of depth 2 under `ns.nested` and
`onceObjectNestedCallRefines` at the claims of the `cᵢ`; then
`OnceObjectNestedRefines.of_cellsDefinedCheck`. The lookups, the shapes, the checks of the bodies
and the separation of the cells are checked by the kernel (`Eq.refl`, `decide`). The kernel's
cost of the theorems, or the zero cost, with the environment of before, when a step fails, an
error, a runtime one included, stops the attempt (the trace class `CertiLean.kernel` prints the
reason) or half of the heartbeats are spent; the attempt runs with half of the heartbeats
left. -/
def Once.addObjectNestedClaim (configName : Name) (evaluation : Evaluation)
    (recordE evaluationE validE checksE : Expr) (ns f : Name) : Elab.Term.TermElabM KernelCost := do
  let env ← getEnv
  let context ← readThe Core.Context
  let now ← IO.getNumHeartbeats
  let used := now - context.initHeartbeats
  if context.maxHeartbeats != 0 && 2 * used > context.maxHeartbeats then return {}
  let bounded (ctx : Core.Context) : Core.Context :=
    if ctx.maxHeartbeats == 0 then ctx
    else { ctx with initHeartbeats := now, maxHeartbeats := (ctx.maxHeartbeats - used) / 2 }
  let indexOf (c : Name) : MetaM Nat := do
    let some index := evaluation.definitions.findIdx? (·.declaration.name == c)
      | throwError "no C definition of {c}"
    return index
  let codeOf (c : Name) : MetaM (Code .impure) := do
    let some definition := evaluation.definitions[← indexOf c]? | throwError "no definition {c}"
    unless definition.declaration.params.isEmpty do throwError "{c} has parameters"
    let .code code := definition.declaration.value | throwError "{c} has no body"
    return code
  let attempt : Elab.Term.TermElabM KernelCost := do
    let mut kernel : KernelCost := {}
    let add (total cost : KernelCost) : KernelCost :=
      { heartbeats := total.heartbeats + cost.heartbeats,
        milliseconds := total.milliseconds + cost.milliseconds }
    -- The cells of the body, the cells of their initializers, and the leaves.
    let cells := Once.headObjectNames evaluation.functions (← codeOf f)
    if cells.isEmpty then throwError "{f} starts with no object once read"
    let mut middles : Array (Read × List Read) := #[]
    for cell in cells do
      let inner := Once.headObjectNames evaluation.functions (← codeOf cell.name)
      if inner.isEmpty then throwError "the initializer of {cell.name} reads no object once cell"
      middles := middles.push (cell, inner)
    let leaves := middles.toList.flatMap (·.2)
    for leaf in leaves do
      unless (Once.headObjectNames evaluation.functions (← codeOf leaf.name)).isEmpty do
        throwError "the initializer of {leaf.name} reads an object once cell"
    let (bits, bitsEq) ← Quote.unquoteSourceIdentifiers (← getConstInfo (ns ++ `evaluation)).value!
    let inline := configName == ``Config.lp64InlineClosure
    let scopeOf (c : Name) : Name :=
      ns ++ `nested ++ `init ++ .mkSimple (c.componentsRev.head?.map toString |>.getD "")
    -- The leaves.
    let mut leafData : Array Once.ObjectLeaf := #[]
    for leaf in leaves do
      if leafData.any (·.name == leaf.name) then
        throwError "two initializers read the once cell of {leaf.name}"
      let (data, cost) ← Once.objectLeaf leaf.name (scopeOf leaf.name) configName evaluation
        (← indexOf leaf.name) recordE evaluationE validE checksE bits bitsEq (Once.typeE leaf)
      kernel := add kernel cost
      leafData := leafData.push data
    let leafOf (name : Name) : MetaM Once.ObjectLeaf := do
      let some data := leafData.find? (·.name == name) | throwError "no leaf {name}"
      return data
    -- The IR types of the cells, the premise of the claim.
    let typeEntry := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name) (mkConst ``Lean.Expr)
    let typePairs := (cells ++ leaves).map fun read =>
      mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Name) (mkConst ``Lean.Expr)
        (toExpr read.name) (Once.typeE read)
    let typesE ← mkListLit typeEntry typePairs
    let typeIndex (name : Name) : MetaM Nat := do
      let some index := (cells ++ leaves).findIdx? (·.name == name) | throwError "no type {name}"
      return index
    let valueType ← mkArrow (mkConst ``Name) (mkConst ``CertiLean.Runtime.Value)
    let runType ← Once.runType
    let refl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    -- The levels: each closed term read by the body at depth 1, then the body at depth 2.
    let levelScopes := middles.toList.map fun (cell, _) => scopeOf cell.name
    let mut levels : Array (List (Read × Expr) × Expr) := #[]
    for (cell, _) in middles, scope in levelScopes do
      let initOf (name : Name) : MetaM Expr := return (← leafOf name).function
      let (reads, nextE, cost) ← Once.objectLevel scope evaluation (← indexOf cell.name) recordE
        evaluationE validE checksE bits bitsEq 1 initOf inline
      kernel := add kernel cost
      levels := levels.push (reads, nextE)
    let fScope := ns ++ `nested
    let initOfCell (name : Name) : MetaM Expr := do
      let some index := cells.findIdx? (·.name == name) | throwError "no cell {name}"
      return mkApp (mkConst ``Closing.Input.function) (mkConst (levelScopes[index]! ++ `input))
    let (fReads, fNext, cost) ← Once.objectLevel fScope evaluation (← indexOf f) recordE
      evaluationE validE checksE bits bitsEq 2 initOfCell inline
    kernel := add kernel cost
    let factsType (value : Expr) : MetaM Expr :=
      withLocalDeclD `entry typeEntry fun entry => do
        let member ← mkAppM ``Membership.mem #[typesE, entry]
        withLocalDeclD `member member fun memberE => do
          let name := mkApp3 (mkConst ``Prod.fst [.zero, .zero]) (mkConst ``Name)
            (mkConst ``Lean.Expr) entry
          let type := mkApp3 (mkConst ``Prod.snd [.zero, .zero]) (mkConst ``Name)
            (mkConst ``Lean.Expr) entry
          mkForallFVars #[entry, memberE] (mkAnd
            (mkApp2 (mkConst ``GeneratedValueType) (mkApp value name) type)
            (mkApp (mkConst ``CertiLean.Runtime.Value.IsObject) (mkApp value name)))
    let factAt (facts : Expr) (name : Name) : MetaM Expr := do
      let index ← typeIndex name
      return mkApp2 facts typePairs[index]! (← Module.memAt typeEntry typePairs index)
    let readNameE (inputE read : Expr) : Expr :=
      mkApp2 (mkConst ``Closing.Input.ObjectColdRead.name) inputE read
    let lookupE (runs : Expr) : MetaM Expr :=
      withLocalDeclD `name (mkConst ``Name) fun name => do
        mkLambdaFVars #[name] (← mkAppM ``List.lookup #[name, runs])
    let runEntry := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name) runType
    let runPair (name : Name) (run : Expr) : Expr :=
      mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Name) runType (toExpr name) run
    -- The arguments up to `valueFacts` of both theorems at a level.
    let headArguments (head : Expr) (scope : Name) (depth : Nat) (reads : List Expr) (nextE : Expr)
        (inner : Expr) (value facts : Expr) (names : List Name) : MetaM (Array Expr) := do
      let inputE := mkConst (scope ++ `input)
      let readyE := mkConst (scope ++ `ready)
      let readType := mkApp (mkConst ``Closing.Input.ObjectColdRead) inputE
      let mut arguments := #[inputE,
        mkApp2 (mkConst ``Closing.Input.LineCalleeReady.toCalleeEntryReady) inputE readyE,
        mkApp2 (mkConst ``Closing.Input.LineCalleeReady.calleeBody) inputE readyE,
        mkConst (scope ++ `links), mkConst (scope ++ `linked), mkNatLit depth,
        ← mkListLit readType reads, nextE, inner]
      arguments := arguments.push (← mkEqRefl (← Once.nextBinder head arguments).appArg!)
      arguments := arguments.push (← Once.forallMemRefl (← Once.nextBinder head arguments) reads)
      arguments := arguments.push
        (← mkDecideProof (← Core.betaReduce (← Once.nextBinder head arguments)))
      arguments := arguments.push
        (← mkDecideProof (← Core.betaReduce (← Once.nextBinder head arguments)))
      arguments := arguments ++ #[mkConst (scope ++ `body_ready), value]
      arguments := arguments.push (← Once.forallMemOf (← Once.nextBinder head arguments)
        (← (reads.zip names).mapM fun (read, name) => return (read, ← factAt facts name)))
      return arguments
    let cellEntry := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name)
      (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Clight.Ident) (mkConst ``Clight.Ident))
    withLocalDeclD `value valueType fun value => do
    withLocalDeclD `facts (← factsType value) fun facts => do
      -- The claim of each closed term read by the body, at depth 1.
      let runsHead := mkConst ``Closing.Input.CalleeEntryReady.onceObjectInitRunsCallRefines
      let mut claims : Array (Expr × Expr) := #[]
      let mut cellKernel : KernelCost := {}
      for (cell, inner) in middles, (reads, nextE) in levels, scope in levelScopes do
        let inputE := mkConst (scope ++ `input)
        let readType := mkApp (mkConst ``Closing.Input.ObjectColdRead) inputE
        let readsE := reads.map (·.2)
        let innerE := Expr.lam `read readType (mkApp (mkConst ``List.nil [.zero]) cellEntry) .default
        let mut arguments ← headArguments runsHead scope 0 readsE nextE innerE value facts
          (inner.map (·.name))
        let runsE ← mkListLit runEntry (← inner.mapM fun leaf => do
          return runPair leaf.name (← leafOf leaf.name).run)
        let initsE ← lookupE runsE
        let initRunE ← withLocalDeclD `read readType fun read => do
          mkLambdaFVars #[read] (← Once.byNameE (readNameE inputE read) runType
            (← inner.mapM fun leaf => do return (leaf.name, (← leafOf leaf.name).run)))
        arguments := arguments ++ #[initsE, initRunE]
        arguments := arguments.push (← Once.forallMemRefl (← Once.nextBinder runsHead arguments)
          readsE)
        let namesBinder ← Once.nextBinder (mkConst ``Closing.Input.ObjectColdRead.lookup_initsAt)
          #[inputE, runType, ← mkListLit readType readsE, runsE]
        arguments := arguments.push (mkAppN (mkConst ``Closing.Input.ObjectColdRead.lookup_initsAt)
          #[inputE, runType, ← mkListLit readType readsE, runsE,
            ← mkEqRefl namesBinder.appArg!])
        let programE := mkApp (mkConst ``Closing.Input.program) inputE
        arguments := arguments.push (← Once.forallMemOf (← Once.nextBinder runsHead arguments)
          (← (readsE.zip inner).mapM fun (read, leaf) => do
            let data ← leafOf leaf.name
            return (read, mkAppN (mkConst ``InitRunsWith.of_objectInitRefines)
              #[programE, mkApp2 (mkConst ``OnceStatics.mk)
                  (mkApp (mkConst ``List.nil [.zero]) cellEntry) value,
                data.function, data.run, data.type, data.refines])))
        arguments := arguments.push (← Once.forallMemOf (← Once.nextBinder runsHead arguments)
          (← (readsE.zip inner).mapM fun (read, leaf) => do
            let data ← leafOf leaf.name
            let object ← Once.okRefl (mkApp (mkConst ``EmitC.Direct.ofImpureType) data.type)
              (mkConst ``EmitC.Surface.CType.leanObjectPointer)
            return (read, mkAppN (mkConst ``KeepsReach.objectFacts)
              #[data.run, data.keeps, data.type, object])))
        let proof := mkAppN runsHead arguments
        let type ← inferType proof
        let name := scope ++ `object_runs
        cellKernel := add cellKernel <| ← addTheorem name
          (← mkForallFVars #[value, facts] type) (← mkLambdaFVars #[value, facts] proof)
          s!"From every world in which the once cells it reads are cold or warm, the initializer \
            of `{cell.name}` refines its body at the runtime of depth 1 \
            (`EndToEnd.OnceCellsCallRefinesAt`), at every map of stored values whose values at \
            the cells are objects of their IR types."
        claims := claims.push (mkApp2 (mkConst name) value facts, type)
      -- The claim of the body at depth 2.
      let nestedHead := mkConst ``Closing.Input.CalleeEntryReady.onceObjectNestedCallRefines
      let inputE := mkConst (fScope ++ `input)
      let readType := mkApp (mkConst ``Closing.Input.ObjectColdRead) inputE
      let readsE := fReads.map (·.2)
      let part (index : Nat) (extract : Expr → Expr) : MetaM Expr := do
        let some (_, type) := claims[index]? | throwError "no claim {index}"
        return extract type
      let byRead (type : Expr) (extract : Nat → MetaM Expr) : MetaM Expr :=
        withLocalDeclD `read readType fun read => do
          mkLambdaFVars #[read] (← Once.byNameE (readNameE inputE read) type
            (← cells.zipIdx.mapM fun (cell, index) => do return (cell.name, ← extract index)))
      let cellsType := mkApp (mkConst ``List [.zero]) cellEntry
      let staticsOf (type : Expr) : Expr := type.getAppArgs[2]!.appFn!.appArg!
      let tableOf (type : Expr) : Expr := type.getAppArgs[3]!.appFn!.appArg!
      let innerE ← byRead cellsType fun index => part index tableOf
      let mut arguments ← headArguments nestedHead fScope 1 readsE fNext innerE value facts
        (cells.map (·.name))
      let cellInput (index : Nat) : Expr := mkConst (levelScopes[index]! ++ `input)
      let declarationType := mkApp (mkConst ``Decl) (mkConst ``Purity.impure)
      let codeType := mkApp (mkConst ``Code) (mkConst ``Purity.impure)
      let initsType ← mkArrow (mkConst ``Name) (mkApp (mkConst ``Option [.zero]) runType)
      let initDeclE ← byRead declarationType fun index =>
        return mkApp (mkConst ``Closing.Input.declaration) (cellInput index)
      let initCodeE ← byRead codeType fun index =>
        return mkApp (mkConst ``Closing.Input.code) (cellInput index)
      let initCellsE ← byRead cellsType fun index => part index staticsOf
      let innerInitsE ← byRead initsType fun index => part index fun type => type.getAppArgs[4]!
      let runsE ← mkListLit runEntry (← cells.zipIdx.mapM fun (cell, index) => do
        let some (_, type) := claims[index]? | throwError "no claim {index}"
        return runPair cell.name (mkAppN (mkConst ``CellsRun)
          #[type.getAppArgs[4]!, value, mkApp (mkConst ``Closing.Input.declaration) (cellInput index),
            mkApp (mkConst ``Closing.Input.code) (cellInput index)]))
      let initsE ← lookupE runsE
      arguments := arguments ++ #[initDeclE, initCodeE, initCellsE, innerInitsE, initsE]
      arguments := arguments.push (← Once.forallMemRefl (← Once.nextBinder nestedHead arguments)
        readsE)
      let namesBinder ← Once.nextBinder (mkConst ``Closing.Input.ObjectColdRead.lookup_initsAt)
        #[inputE, runType, ← mkListLit readType readsE, runsE]
      arguments := arguments.push (mkAppN (mkConst ``Closing.Input.ObjectColdRead.lookup_initsAt)
        #[inputE, runType, ← mkListLit readType readsE, runsE, ← mkEqRefl namesBinder.appArg!])
      for _ in [0:2] do
        arguments := arguments.push (← Once.forallMemRefl (← Once.nextBinder nestedHead arguments)
          readsE)
      arguments := arguments.push
        (← mkDecideProof (← Core.betaReduce (← Once.nextBinder nestedHead arguments)))
      arguments := arguments.push (← Once.forallMemOf (← Once.nextBinder nestedHead arguments)
        (readsE.zip (claims.toList.map (·.1))))
      -- `cold`: the initializer of each leaf, its lookup by `Eq.refl` and `KeepsReach`.
      let coldBinder ← Once.nextBinder nestedHead arguments
      let (_, coldP) ← Once.memBinder coldBinder
      let colds ← (readsE.zip middles.toList).mapM fun (read, (_, inner)) => do
        let binder ← whnfR (coldP.beta #[read])
        let (_, leafP) ← Once.memBinder binder
        let proofs ← inner.mapM fun leaf => do
          let data ← leafOf leaf.name
          let nameE := toExpr leaf.name
          let exists_ ← whnfR (leafP.beta #[nameE])
          let #[α, predicate] := exists_.getAppArgs | throwError "no existential"
          let both ← whnfR (predicate.beta #[data.run])
          let some (found, keeps) := both.and? | throwError "no conjunction"
          let foundProof ← mkEqRefl found.appArg!
          return (nameE, mkApp4 (mkConst ``Exists.intro [.succ .zero]) α predicate data.run
            (mkApp4 (mkConst ``And.intro) found keeps foundProof data.keeps))
        return (read, ← Once.forallMemOf binder proofs)
      arguments := arguments.push (← Once.forallMemOf coldBinder colds)
      arguments := arguments.push
        (← mkDecideProof (← Core.betaReduce (← Once.nextBinder nestedHead arguments)))
      arguments := arguments.push (← Once.forallMemRefl (← Once.nextBinder nestedHead arguments)
        readsE)
      arguments := arguments.push (← Once.forallMemOf (← Once.nextBinder nestedHead arguments)
        (← (readsE.zip cells).mapM fun (read, cell) => do
          return (read, ← Once.okRefl (mkApp (mkConst ``EmitC.Direct.ofImpureType)
            (Once.typeE cell)) (mkConst ``EmitC.Surface.CType.leanObjectPointer))))
      let claim := mkAppN nestedHead arguments
      let claimType ← inferType claim
      let staticsE := staticsOf claimType
      let tableE := tableOf claimType
      if staticsE.hasFVar || tableE.hasFVar then
        throwError "the cells of the claim of {f} depend on the stored values"
      let functionE := mkApp (mkConst ``Closing.Input.function) inputE
      let declarationE := mkApp (mkConst ``Closing.Input.declaration) inputE
      let codeE := mkApp (mkConst ``Closing.Input.code) inputE
      let initsLam ← mkLambdaFVars #[value] initsE
      let statement := mkAppN (mkConst ``OnceObjectNestedRefines)
        #[mkApp (mkConst ``Closing.Input.program) inputE, mkNatLit 2, typesE, staticsE, tableE,
          initsLam, functionE, declarationE, codeE]
      let proof := mkAppN (mkConst ``OnceObjectNestedRefines.of_cellsDefinedCheck)
        #[inputE, mkNatLit 2, typesE, staticsE, tableE, initsLam, functionE, declarationE, codeE,
          refl, ← mkLambdaFVars #[value, facts] claim]
      let claimKernel ← addTheorem (ns ++ `refines_initial_nested) statement proof
        (Once.refinesObjectNestedDoc ns f (cells.map (·.name)) (leaves.map (·.name)))
      return add (add kernel cellKernel) claimKernel
  tryCatchRuntimeEx (withTheReader Core.Context bounded attempt) fun e => do
    setEnv env
    trace[CertiLean.kernel] "no {ns ++ `refines_initial_nested}: {e.toMessageData}"
    return {}

end CertiLean.Tactic.Certify

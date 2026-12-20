/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.OnceInitRuns
import CertiLean.EndToEnd.Closing.OnceObjectScalar
import CertiLean.Tactic.Certify.Arithmetic.WarmResult
import CertiLean.Tactic.Certify.OnceInitCalls
import CertiLean.Tactic.Certify.OnceInitObject
import CertiLean.Tactic.Certify.OnceInitObjectNested
import CertiLean.Tactic.Certify.OnceInitStatic

/-!
# The once reads of an initializer, one depth up

A closed term whose initializer reads another once cell gives a function whose cold claim runs
initializers at two depths: the claim of the reader at `depth + 1` takes the claim of each
initializer at `depth` (`Closing.Input.CalleeEntryReady.onceInitRuns` and `onceInitialRefinesAt`).
Both are stated at a C definition whose body starts with a scalar once read, from the same pieces.

* `Once.nestedLevel`: at the C definition at `index` of an evaluation, whose body starts with one
  scalar once read, the declarations `scope.input` (its input on the call route), `scope.ready`
  (the facts of the line callee route, by the kernel's check), `scope.links` and `scope.linked`
  (the functions of `lean.h` its body calls), `scope.body_ready` (the body after the read is
  certified at `EndToEnd.onceColdDispatcherAt program depth`, under `BodyProfile.onceColdAt`, one
  kernel evaluation of `BodyModule.validate`) and `scope.read` (the read, with the initializer
  `initFunction` of its cell).
* `Once.runSteps` and `Once.runProof`: the source run of an initializer whose body is a chain of
  calls, by tactics, the read of a warm cell by `Primitives.withWarmCells_read_scalar`.
* `Once.addNestedInitialClaim`: certify's claim `f.certified.refines_initial_nested`, the cold
  claim of `f` from the initial memory of the program at the depth of its chain of cells, with
  no premise left: the leaf initializer by the call route, each initializer above it by
  `onceInitRuns` at the claim of the one below, and `f` by `onceInitialRefinesAt`.
  `Once.addNoPremiseClaim` tries `Once.addInitialClosedClaim` first; at an object read it tries
  `Once.addObjectInitClaim`, then `Once.addObjectNestedClaim`, then `Once.addObjectScalarClaim`.
* `Once.scalarCells`, `Once.scalarLevels` and `Once.scalarRuns`: the chain of scalar once cells
  below a C definition, the declarations of its levels with their stored values, and the claims
  `init_runs` of its initializers, shared by both claims below.
* `Once.addObjectScalarClaim`: certify's claim `f.certified.refines_initial_nested` at object once
  reads whose initializers start with the read of a scalar once cell and build constructors and
  boxes after it: the scalar chain below each object cell as above, the initializer of each
  object cell by `Closing.Input.CalleeEntryReady.onceInitRunsCallRefines` at the top of its chain,
  and `f` by `Closing.Input.CalleeEntryReady.onceObjectScalarRefines`
  (`EndToEnd.OnceObjectScalarRefines`).

These hold for every C definition that the call route and the body validation take, at every
program and depth; the pinned test is an example.
-/

namespace CertiLean.Runtime

open Lean

/-- Under `withWarmCells`, a name whose stored value is a scalar reads it from no argument, with
the state unchanged (a scalar is persistent in every state). -/
theorem Primitives.withWarmCells_read_scalar {primitives : Primitives}
    {cells : Name → Option Value} {name : Name} {scalar : Scalar} {state : State}
    (stored : cells name = some (.scalar scalar)) :
    (primitives.withWarmCells cells).call name [] state state (.scalar scalar) := by
  rw [Primitives.withWarmCells_call_stored stored]
  exact .read stored fun _ heap => nomatch heap

/-- Under `withWarmCells`, a call of `primitives` at a name without a stored value is a call. -/
theorem Primitives.withWarmCells_of_call {primitives : Primitives}
    {cells : Name → Option Value} {name : Name} {arguments : List Value} {state state' : State}
    {result : Value} (other : cells name = none)
    (call : primitives.call name arguments state state' result) :
    (primitives.withWarmCells cells).call name arguments state state' result := by
  rw [Primitives.withWarmCells_call_other other]
  exact call

end CertiLean.Runtime

namespace CertiLean.Tactic.Certify

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- **One level of nested once reads.** At the C definition at `index` of `evaluation` (of the
record `recordE`, the evaluation `evaluationE`, its facts `validE` and checks `checksE`, and the
source identifiers `bits` with their equation `bitsEq`; `inline` when the evaluation is under
`Config.lp64InlineClosure`), whose body starts with one scalar once
read: the declarations `scope.input`, `scope.ready`, `scope.links`, `scope.linked`,
`scope.body_ready` at the runtime of depth `depth`, and `scope.read` with the initializer
`initFunction`; it returns the rest of the body after the read and the kernel's cost of the
theorems. An error when the body does not start with exactly one once read or a check fails. -/
def Once.nestedLevel (scope : Name) (evaluation : Evaluation) (index : Nat)
    (recordE evaluationE validE checksE bits bitsEq : Expr) (depth : Nat) (initFunction : Expr)
    (inline : Bool) :
    Elab.Term.TermElabM (Expr × KernelCost) := do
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
  let (chain, _, nextE) ← Once.headReads evaluation.functions code codeE
  let [(read, kind, letE)] := chain | throwError "{c} does not start with one once read"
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
    s!"The body of `{c}` after its once read is certified at the runtime of depth {depth}."
  let p ← Once.readProofs inputE letE read
  let partialE := mkAppN (mkConst ``Closing.Input.ScalarColdRead.mk)
    #[inputE, letE, toExpr read.name, toExpr kind, toExpr read.valueType, p.slot, p.cell, p.init,
      initFunction, p.checked, p.surfaceEmission, p.slotLowering, p.defined]
  let definedType := (← whnfR (← inferType partialE)).bindingDomain!
  let readE := mkApp partialE (← mkEqRefl definedType.appArg!)
  addDefinition (scope ++ `read) (← inferType readE) readE
    s!"The once read at the head of the body of `{c}`, of the cell of `{read.name}`."
  return (nextE, kernel)

/-- The tactics of the source run of a body `code` of `let`s of full applications of variables
followed by a `return`, in the table of once cells whose names are `cells` (the warm cells of
`Primitives.withWarmCells`): for each `let`, `Exec.letStep` of the call, a read of its warm cell
(`Primitives.withWarmCells_read_scalar`) at a name of `cells`, or of the small `Int` `i` stored as
a tagged payload (`Scale.readTag`) at a name `c` with `(c, i)` in `ints`; a step of the `Int`
arithmetic (`Source.Model.Prim.intArith`, on small `Int`s by `decide`) on variables whose small
`Int`s are known, the variables of `known` and of the reads and steps before; else the row of the
call (`Source.Model.Prim.row`, by `rfl`); then `Exec.return`, by `rfl`. An error at any other
node. -/
partial def Once.runSteps (cells : List Name) (ints : List (Name × Int) := [])
    (known : List (FVarId × Int) := []) :
    Code .impure → Elab.Term.TermElabM (Array (TSyntax `tactic))
  | .let declaration next => do
    let .fap name arguments := declaration.value
      | throwError "the let of {declaration.binderName} is no full application"
    let some argumentInts := arguments.toList.mapM fun
        | .fvar id => some (known.lookup id)
        | _ => none
      | throwError "the call of {name} has an argument that is no variable"
    let op? := Source.Model.IntOp.all.find? (·.name == name)
    let quoteInt (i : Int) : Elab.Term.TermElabM Term :=
      if i < 0 then `(term| (-$(quote i.natAbs) : Int)) else `(term| ($(quote i.toNat) : Int))
    let (call, result?) ← match ints.lookup name, op?, argumentInts.mapM id with
      | some i, _, _ =>
        let call ← `(term| CertiLean.Source.closedCall_prim
          (CertiLean.Tactic.Certify.Scale.readTag (by rfl)))
        pure (call, some i)
      | none, some op, some values =>
        let some i := op.eval values | throwError "{name} does not apply to {values}"
        let opS := mkIdent (`CertiLean.Source.Model.IntOp ++ match op with
          | .neg => `neg | .add => `add | .sub => `sub | .mul => `mul | .tdiv => `tdiv
          | .tmod => `tmod | .ediv => `ediv | .emod => `emod)
        let valuesS ← values.toArray.mapM quoteInt
        let mut reps ← `(term| .nil)
        for _ in values do reps ← `(term| .cons (.inl ⟨by decide, rfl⟩) $reps)
        let step ← `(term| CertiLean.Source.closedCall_prim
          (CertiLean.Runtime.Primitives.withWarmCells_of_call (by rfl)
            (CertiLean.Source.Model.Prim.intArith (op := $opS) (is := [$valuesS,*]) $reps rfl
              (Or.inl ⟨by decide, rfl, rfl⟩))))
        -- Elaborated last, at the values of the arguments.
        let call ← `(term| by exact $step)
        pure (call, some i)
      | none, _, _ =>
        let call ← if cells.contains name then
            `(term| CertiLean.Source.closedCall_prim
              (CertiLean.Runtime.Primitives.withWarmCells_read_scalar (by rfl)))
          else
            `(term| CertiLean.Source.closedCall_prim
              (CertiLean.Runtime.Primitives.withWarmCells_of_call (by rfl)
                (by exact CertiLean.Source.Model.Prim.row rfl)))
        pure (call, none)
    let mut evalArgs ← `(term| .nil)
    for _ in arguments do evalArgs ← `(term| .cons (.fvar rfl) $evalArgs)
    let step ← `(tactic| refine .letStep (.fullApply (by exact $evalArgs) $call) ?_)
    let known := match result? with
      | some i => (declaration.fvarId, i) :: known
      | none => known
    return #[step] ++ (← Once.runSteps cells ints known next)
  | .return _ => return #[← `(tactic| refine .return ?_), ← `(tactic| rfl)]
  | _ => throwError "the body is no chain of calls"

/-- The proof of the source run `type` of an initializer, `∀ state, ∃ bodyState, Exec … ∧
leave state bodyState = state`: after the rewrite by `codeEq` (the equation of its body), the
tactics `steps` (`Once.runSteps`) on the run and `rfl` on the state left. An error when a goal
stays open. -/
def Once.runProof (type : Expr) (codeEq : Name) (steps : Array (TSyntax `tactic)) :
    Elab.Term.TermElabM Expr := do
  let goal ← mkFreshExprMVar type
  let codeEqS := mkIdent codeEq
  let remaining ← Tactic.run goal.mvarId! do
    Tactic.evalTactic (← `(tactic| intro state))
    Tactic.evalTactic (← `(tactic| rw [$codeEqS:ident]))
    -- Fresh hole names at each run of one elaboration (the holes of an earlier run are assigned).
    Tactic.evalTactic (← withFreshMacroScope `(tactic| refine ⟨?body, ?exec, ?leave⟩))
    let goals ← Tactic.getGoals
    let tagged (tag : Name) : Tactic.TacticM MVarId := do
      for goal in goals do
        if (← goal.getTag).eraseMacroScopes == tag then return goal
      throwError "no goal {tag}"
    let exec ← tagged `exec
    let leave ← tagged `leave
    Tactic.setGoals [exec]
    for step in steps do Tactic.evalTactic step
    Tactic.setGoals [leave]
    Tactic.evalTactic (← `(tactic| rfl))
    Tactic.setGoals (← goals.filterM fun goal => return !(← goal.isAssigned))
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  unless remaining.isEmpty do throwError "the source run leaves {remaining.length} goals"
  let proof ← instantiateMVars goal
  if proof.hasMVar then throwError "the source run has a hole"
  return proof

/-- The proof of the binder `∀ x ∈ [element], p x` from a proof `proof` of `p element`
(`List.forall_mem_singleton`), unchecked: the kernel checks `proof` at `p element`. -/
def Once.forallMemSingletonE (binder element proof : Expr) : MetaM Expr := do
  let .forallE _ type (.forallE _ _ body _) _ := binder
    | throwError "no binder over a list:{indentExpr binder}"
  let iff ← mkAppOptM ``List.forall_mem_singleton
    #[type, Expr.lam `x type (body.lowerLooseBVars 1 1) .default, element]
  let some (lhs, rhs) := (← inferType iff).iff? | throwError "no equivalence"
  return mkApp4 (mkConst ``Iff.mpr) lhs rhs iff proof

/-- The arguments `input` … `initReads` of `Closing.Input.CalleeEntryReady.onceInitRuns` and
`onceInitialRefinesAt` (the theorem `head`) at the declarations of `Once.nestedLevel` at `scope`
with the rest `nextE` of the body after its read: the read `scope.read` at depth `depth`, the
table `valueE` of stored values, whose value at the read is `readValue = .scalar s`, the cells
`innerCells` that the initializer of the read reads and the proof `innerRuns` of its
`OnceInitRunsWith` at `depth`. The shape of the body, the order of the cells of `innerCells` and
the lookups of the links are checked by the kernel (`Eq.refl`, `decide`). -/
def Once.levelArguments (head : Expr) (scope : Name) (nextE : Expr) (depth : Nat)
    (valueE readValue innerCells innerRuns : Expr) : MetaM (Array Expr) := do
  let inputE := mkConst (scope ++ `input)
  let readyE := mkConst (scope ++ `ready)
  let readE := mkConst (scope ++ `read)
  let readType := mkApp (mkConst ``Closing.Input.ScalarColdRead) inputE
  let mut arguments := #[inputE,
    mkApp2 (mkConst ``Closing.Input.LineCalleeReady.toCalleeEntryReady) inputE readyE,
    mkApp2 (mkConst ``Closing.Input.LineCalleeReady.calleeBody) inputE readyE,
    mkConst (scope ++ `links), mkConst (scope ++ `linked), mkNatLit depth,
    ← mkListLit readType [readE], nextE, .lam `read readType innerCells .default]
  let shape ← Once.nextBinder head arguments
  arguments := arguments.push (← mkEqRefl shape.appArg!)
  let apart ← Once.nextBinder head arguments
  arguments := arguments.push (← mkAppOptM ``List.pairwise_singleton
    #[none, apart.appFn!.appArg!, readE])
  let ownApart ← Once.nextBinder head arguments
  arguments := arguments.push (← mkDecideProof (← Core.betaReduce ownApart))
  arguments := arguments.push
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
  arguments := arguments ++ #[mkConst (scope ++ `body_ready), valueE]
  let typed := mkApp (mkConst ``GeneratedValueType.scalar) readValue.appArg!
  arguments := arguments.push
    (← Once.forallMemSingletonE (← Once.nextBinder head arguments) readE typed)
  arguments := arguments.push
    (← Once.forallMemSingletonE (← Once.nextBinder head arguments) readE innerRuns)
  return arguments

/-- The Lean meaning `lean` of a closed term at the type `monoType` of its `let` in the mono phase:
`lean` itself at that type; its field `Char.val`, `Int8.toUInt8`, `Int16.toUInt16`,
`Int32.toUInt32`, `Int64.toUInt64` or `ISize.toUSize` for a `Char` or a signed integer read at
the unsigned type that represents it there; an error at any other type. -/
def Once.monoMeaning (lean monoType : Expr) : MetaM Expr := do
  let type ← inferType lean
  if ← isDefEq type monoType then return lean
  let field? : Option Name := match type.constName?, monoType.constName? with
    | some ``Char, some ``UInt32 => some ``Char.val
    | some ``Int8, some ``UInt8 => some ``Int8.toUInt8
    | some ``Int16, some ``UInt16 => some ``Int16.toUInt16
    | some ``Int32, some ``UInt32 => some ``Int32.toUInt32
    | some ``Int64, some ``UInt64 => some ``Int64.toUInt64
    | some ``ISize, some ``USize => some ``ISize.toUSize
    | _, _ => none
  let some field := field?
    | throwError "the meaning of type{indentExpr type}\nis read at the type{indentExpr monoType}"
  return mkApp (mkConst field) lean

/-- The Lean meaning of the closed term `c` of `evaluation` (`Once.closedMeaning?`) whose code
reads the closed terms of `known`, each with its Lean meaning and that meaning at the type of its
`let` (`Once.monoMeaning`): at the Lean meanings first, since the mono code may still apply the
functions of the Lean type (`Int8.neg` to an `Int8` read as a `UInt8`), else at the meanings at
the types of the `let`s (`UInt32.add` to a `Char` read as a `UInt32`), with the reason of the
second attempt when both fail. -/
def Once.readerMeaning? (evaluation : Evaluation) (c : Name) (known : List (Name × Expr × Expr)) :
    MetaM (Except String Expr) := do
  match ← Once.closedMeaning? evaluation c (known.map fun (n, lean, _) => (n, lean)) with
  | .ok lean => return .ok lean
  | .error _ => Once.closedMeaning? evaluation c (known.map fun (n, _, mono) => (n, mono))

/-- The docstring of the claim `f.certified.refines_initial_nested` of the function `f`, whose
body reads the closed terms `cells`, the first read by the body, each other by the initializer
of the one before. -/
def Once.refinesNestedDoc (ns f : Name) (cells : List Name) : String :=
  s!"The cold claim of `{f}` from the initial memory of the program with no premise left: the \
    Clight function `{ns ++ `nested ++ `input}` refines the impure LCNF body of `{f}` at the \
    runtime of depth {cells.length} (`EndToEnd.OnceInitialRefinesAt`), in which the once cells of \
    the closed terms {Once.namesText cells} are cold or warm. The body reads the first; the \
    initializer of each other than the last reads the next, and its claim \
    `{ns ++ `nested ++ `init}.<c>.init_runs` (`Closing.Input.CalleeEntryReady.onceInitRuns`) \
    runs it from every world in which the cells it reads are cold or warm; the initializer of \
    the last is certified by the call route. The stored values are the scalars of the Lean \
    meanings of the closed terms (`{ns ++ `nested ++ `value}`)."

/-- The index of the C definition of `c` in `evaluation`; an error when there is none. -/
def Once.indexOf (evaluation : Evaluation) (c : Name) : MetaM Nat := do
  let some index := evaluation.definitions.findIdx? (·.declaration.name == c)
    | throwError "no C definition of {c}"
  return index

/-- The body of the C definition of `c` in `evaluation`; an error when it has none. -/
def Once.codeOf (evaluation : Evaluation) (c : Name) : MetaM (Code .impure) := do
  let some definition := evaluation.definitions[← Once.indexOf evaluation c]?
    | throwError "no definition {c}"
  let .code code := definition.declaration.value | throwError "{c} has no body"
  return code

/-- The chain of once cells below the C definition `top`: the closed term that the body of `top`
reads first (`Once.onceRead?`), the one that its initializer reads first, and so on up to an
initializer that starts with no once read; the leaf first, each with the IR type of its `let` in
the body that reads it. -/
def Once.scalarCells (evaluation : Evaluation) (top : Name) : MetaM (List (Name × Expr)) := do
  let mut cells : List (Name × Expr) := []
  let mut current := top
  for _ in [0:evaluation.definitions.length] do
    let some read := Once.onceRead? evaluation.functions (← Once.codeOf evaluation current) | break
    cells := (read.name, mkConst read.typeName) :: cells
    current := read.name
  return cells

/-- The declarations of a chain of scalar once reads below a C definition `top`
(`Once.scalarLevels`): its cells, the leaf first; the levels above the leaf, ending with `top`;
the rest of the body of each level after its read; the function of the initializer of the leaf,
the program of the first level, the stored value of the leaf and the proof of `OnceInitRefines`
of its initializer; and the stored value of each cell. -/
structure Once.ScalarLevels where
  cells : List (Name × Expr)
  levels : List Name
  nexts : Array Expr
  leafFunction : Expr
  firstProgram : Expr
  leafValue : Expr
  leafRefines : Expr
  values : Array (Name × Expr)

/-- **The levels of a chain of scalar once reads.** For the C definition `top` of `evaluation` (of
the record `recordE` under the configuration `configName`, the evaluation `evaluationE`, its facts
`validE`, checks `checksE` and source identifiers `bits` with their equation `bitsEq`), whose
chain of cells `cells = [c₀, …, cₙ]` (`Once.scalarCells`, the leaf `c₀` first) is given: the leaf
on the call route at its Lean meaning (`Once.initializerComputes` under `scopeOf c₀ .certified.*`,
its stored value and `OnceInitRefines` by `Once.initRefinesProof`); each `cⱼ` for `j ≥ 1` the
declarations of `Once.nestedLevel` at depth `j` under `scopeOf cⱼ`, and `top` those of depth
`n + 1` under `topScope`, the initializer of each level the function of the one below; the stored
value of each `cⱼ` for `j ≥ 1` the scalar of its Lean meaning (`Once.readerMeaning?` with the
meanings of the cells below it). An error when a step fails. -/
def Once.scalarLevels (spent : IO.Ref (Nat × Array StepCost)) (configName : Name)
    (evaluation : Evaluation) (recordE evaluationE validE checksE bits bitsEq : Expr)
    (scopeOf : Name → Name) (top topScope : Name) (cells : List (Name × Expr)) :
    Elab.Term.TermElabM (Once.ScalarLevels × KernelCost) := do
  let mut kernel : KernelCost := {}
  let add (total cost : KernelCost) : KernelCost :=
    { heartbeats := total.heartbeats + cost.heartbeats,
      milliseconds := total.milliseconds + cost.milliseconds }
  let some (leaf, leafType) := cells.head? | throwError "no once cell"
  let fail {α : Type} (reason : String) : DecisionM α :=
    throwThe Rejection { phase := "once", reason }
  -- The leaf, on the call route.
  let leafLean ← match ← Once.closedMeaning? evaluation leaf with
    | .ok lean => pure lean
    | .error reason => throwError "no Lean meaning of {leaf}: {reason}"
  let leafScope := scopeOf leaf
  match ← ExceptT.run (Once.initializerComputes spent leaf leafScope configName evaluation
      (← Once.indexOf evaluation leaf) recordE evaluationE validE checksE leafLean fail) with
    | .ok _ => pure ()
    | .error rejection => throwError "the call route rejects {leaf}: {rejection.reason}"
  let leafFunctionE := mkConst (leafScope ++ `certified ++ `function)
  -- The declarations of each level, the initializer of each level the function of the one before.
  let levels := (cells.drop 1).map (·.1) ++ [top]
  let mut initFunction := leafFunctionE
  let mut nexts : Array Expr := #[]
  for c in levels, depth in [1:levels.length + 1] do
    let scope := if c == top then topScope else scopeOf c
    let (nextE, cost) ← Once.nestedLevel scope evaluation (← Once.indexOf evaluation c) recordE
      evaluationE validE checksE bits bitsEq depth initFunction
      (configName == ``Config.lp64InlineClosure)
    kernel := add kernel cost
    nexts := nexts.push nextE
    initFunction := mkApp (mkConst ``Closing.Input.function) (mkConst (scope ++ `input))
  -- The stored values: the scalars of the Lean meanings.
  let firstScope := if levels[0]! == top then topScope else scopeOf levels[0]!
  let firstProgramE := mkApp (mkConst ``Closing.Input.program) (mkConst (firstScope ++ `input))
  let (leafValue, leafRefines) ← Once.initRefinesProof firstProgramE leafFunctionE
    (leafScope ++ `certified ++ `computes)
  let mut known : List (Name × Expr × Expr) :=
    [(leaf, leafLean, ← Once.monoMeaning leafLean leafType)]
  let mut values : Array (Name × Expr) := #[(leaf, leafValue)]
  for (c, monoType) in cells.drop 1 do
    let lean ← match ← Once.readerMeaning? evaluation c known with
      | .ok lean => pure lean
      | .error reason => throwError "no Lean meaning of {c}: {reason}"
    let signature ← match ← parameterSignatureOf? lean (← inferType lean) [] with
      | .ok signature => pure signature
      | .error reason => throwError "the closed term {c}: {reason}"
    let signature ← match ← signature.scalarSignature? with
      | .ok signature => pure signature
      | .error reason => throwError "the closed term {c}: {reason}"
    values := values.push (c, mkApp (mkConst ``CertiLean.Runtime.Value.scalar)
      (LeanScalar.encode lean signature.result))
    known := (c, lean, ← Once.monoMeaning lean monoType) :: known
  let chain : Once.ScalarLevels :=
    { cells := cells, levels := levels, nexts := nexts, leafFunction := leafFunctionE,
      firstProgram := firstProgramE, leafValue := leafValue, leafRefines := leafRefines,
      values := values }
  return (chain, kernel)

/-- **The initializers of a chain of scalar once reads.** For the levels `chain` of
`Once.scalarLevels` and the constant `valueE` of a map of stored values that agrees with
`chain.values`: the body equation `scopeOf c .code_eq` and the claim `scopeOf c .init_runs` of
each level `c` below the top (`Closing.Input.CalleeEntryReady.onceInitRuns` at the claim of the
one below, the leaf by `OnceInitRunsWith.of_initRefines`, the source run by `Once.runSteps` and
`Once.runProof`). It returns the stored value of the cell that the top reads, the cells that its
initializer reads, the proof of `OnceInitRunsWith` of that initializer and the kernel's cost. -/
def Once.scalarRuns (evaluation : Evaluation) (scopeOf : Name → Name) (chain : Once.ScalarLevels)
    (valueE : Expr) : Elab.Term.TermElabM (Expr × Expr × Expr × KernelCost) := do
  let mut kernel : KernelCost := {}
  let add (total cost : KernelCost) : KernelCost :=
    { heartbeats := total.heartbeats + cost.heartbeats,
      milliseconds := total.milliseconds + cost.milliseconds }
  let valueOf (c : Name) : Expr :=
    (chain.values.find? (·.1 == c)).map (·.2) |>.getD valueE
  let runsHead := mkConst ``Closing.Input.CalleeEntryReady.onceInitRuns
  let cellType := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name)
    (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Clight.Ident) (mkConst ``Clight.Ident))
  let mut innerCells := mkApp (mkConst ``List.nil [.zero]) cellType
  let mut innerRuns := mkAppN (mkConst ``OnceInitRunsWith.of_initRefines)
    #[chain.firstProgram, mkApp2 (mkConst ``OnceStatics.mk) innerCells valueE,
      chain.leafFunction, chain.leafValue, ← mkEqRefl innerCells, chain.leafRefines]
  let mut readValue := chain.leafValue
  for c in chain.levels.dropLast, depth in [0:chain.levels.length] do
    let scope := scopeOf c
    let inputE := mkConst (scope ++ `input)
    let code ← Once.codeOf evaluation c
    let codeE ← match Quote.quoteCode code with
      | .ok codeE => pure codeE
      | .error reason => throwError "the body of {c}: {reason}"
    let codeEq := scope ++ `code_eq
    kernel := add kernel <| ← addTheorem codeEq
      (← mkEq (mkApp (mkConst ``Closing.Input.code) inputE) codeE) (← mkEqRefl codeE)
      s!"The body of the C definition of `{c}`."
    let mut arguments ← Once.levelArguments runsHead scope chain.nexts[depth]! depth valueE
      readValue innerCells innerRuns
    let parameters ← Once.nextBinder runsHead arguments
    arguments := arguments.push (← mkEqRefl parameters.appArg!)
    let noParams ← Once.nextBinder runsHead arguments
    arguments := arguments.push (← mkEqRefl noParams.appArg!)
    arguments := arguments.push (mkApp valueE (toExpr c))
    let readNames := match Once.onceRead? evaluation.functions code with
      | some read => [read.name]
      | none => []
    let run ← Once.runProof (← Once.nextBinder runsHead arguments) codeEq
      (← Once.runSteps readNames [] [] code)
    arguments := arguments.push run
    let proof := mkAppN runsHead arguments
    let type ← Core.betaReduce (← inferType proof)
    let runsName := scope ++ `init_runs
    kernel := add kernel <| ← addTheorem runsName type proof
      s!"From every world in which the once cells it reads are cold or warm, the call of the \
        initializer of `{c}` returns its stored value at the runtime of depth {depth + 1}."
    innerCells := type.getAppArgs[2]!.appFn!.appArg!
    innerRuns := mkConst runsName
    readValue := valueOf c
  return (readValue, innerCells, innerRuns, kernel)

/-- The claim `ns.refines_initial_nested` of the function `f` of the evaluation `evaluation` (of
the record `recordE` under the configuration `configName`, the evaluation `evaluationE`, its facts
`validE` and checks `checksE`), whose body starts with the scalar once read of one closed term
`first` (`reads = [first]`) whose initializer reads another once cell. The cells
`c₀, …, cₙ = first` follow the first once read of each initializer (`Once.scalarCells`) up to the
initializer `c₀` that starts with none. The leaf and the levels `cⱼ` for `j ≥ 1` under
`ns.nested.init.<cⱼ>`, and `f` at depth `n + 1` under `ns.nested`, take `Once.scalarLevels`; the
stored values `ns.nested.value` are those of the cells; the claims
`ns.nested.init.<cⱼ>.init_runs` take `Once.scalarRuns`; `f` takes
`Closing.Input.CalleeEntryReady.onceInitialRefinesAt`. The kernel's cost of the theorems, or the
zero cost, with the environment of before, when a step fails, an error, a runtime one included,
stops the attempt (the trace class `CertiLean.kernel` prints the reason) or half of the
heartbeats are spent; the attempt runs with half of the heartbeats left. -/
def Once.addNestedInitialClaim (spent : IO.Ref (Nat × Array StepCost)) (configName : Name)
    (evaluation : Evaluation) (recordE evaluationE validE checksE : Expr) (ns f : Name)
    (reads : List Name) : Elab.Term.TermElabM KernelCost := do
  let [first] := reads | return {}
  let env ← getEnv
  let context ← readThe Core.Context
  let now ← IO.getNumHeartbeats
  let used := now - context.initHeartbeats
  if context.maxHeartbeats != 0 && 2 * used > context.maxHeartbeats then return {}
  let bounded (ctx : Core.Context) : Core.Context :=
    if ctx.maxHeartbeats == 0 then ctx
    else { ctx with initHeartbeats := now, maxHeartbeats := (ctx.maxHeartbeats - used) / 2 }
  let attempt : Elab.Term.TermElabM KernelCost := do
    let add (total cost : KernelCost) : KernelCost :=
      { heartbeats := total.heartbeats + cost.heartbeats,
        milliseconds := total.milliseconds + cost.milliseconds }
    let cells ← Once.scalarCells evaluation f
    unless cells.getLast?.map (·.1) == some first && cells.length ≥ 2 do
      throwError "the initializer of {first} reads no once cell"
    let (bits, bitsEq) ← Quote.unquoteSourceIdentifiers (← getConstInfo (ns ++ `evaluation)).value!
    let scopeOf (c : Name) : Name :=
      ns ++ `nested ++ `init ++ .mkSimple (c.componentsRev.head?.map toString |>.getD "")
    let (chain, kernel) ← Once.scalarLevels spent configName evaluation recordE evaluationE validE
      checksE bits bitsEq scopeOf f (ns ++ `nested) cells
    let some valueMap ← Once.valueMap chain.values.toList | throwError "no stored value"
    let valueName := ns ++ `nested ++ `value
    addDefinition valueName (← inferType valueMap) valueMap
      s!"The stored values of the once cells of `{f}` and of their initializers: the scalars of \
        the Lean meanings of the closed terms {Once.namesText (cells.map (·.1))}."
    let valueE := mkConst valueName
    let (readValue, innerCells, innerRuns, runsKernel) ←
      Once.scalarRuns evaluation scopeOf chain valueE
    let mut kernel := add kernel runsKernel
    -- The function: the cold claim from the initial memory at the claim of its initializer.
    let initialHead := mkConst ``Closing.Input.CalleeEntryReady.onceInitialRefinesAt
    let mut arguments ← Once.levelArguments initialHead (ns ++ `nested) chain.nexts.back!
      (chain.levels.length - 1) valueE readValue innerCells innerRuns
    let chunk ← withLocalDeclD `name (mkConst ``Name) fun name => do
      mkLambdaFVars #[name] (mkApp (mkConst ``OnceStatics.slotChunk) (mkApp valueE name))
    arguments := arguments.push chunk
    let fits ← forallBoundedTelescope (← Once.nextBinder initialHead arguments) (some 2)
      fun entries le => do mkLambdaFVars entries (mkApp (mkConst ``Nat.le_refl) le.appArg!)
    arguments := arguments.push fits
    arguments := arguments.push
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    let proof := mkAppN initialHead arguments
    kernel := add kernel <| ← addTheorem (ns ++ `refines_initial_nested)
      (← Core.betaReduce (← inferType proof)) proof
      (Once.refinesNestedDoc ns f (cells.map (·.1)).reverse)
    return kernel
  tryCatchRuntimeEx (withTheReader Core.Context bounded attempt) fun e => do
    setEnv env
    trace[CertiLean.kernel] "no {ns ++ `refines_initial_nested}: {e.toMessageData}"
    return {}

/-- The docstring of the claim `f.certified.refines_initial_nested` of `f` at object once reads of
the closed terms `cells` whose initializers start with scalar once reads of the chains of closed
terms `scalars`, at the runtime of depth `depth`. -/
def Once.refinesObjectScalarDoc (ns f : Name) (cells scalars : List Name) (depth : Nat) :
    String :=
  s!"The object claim of `{f}` from the initial memory of the program with no premise left \
    (`EndToEnd.OnceObjectScalarRefines`): at every map of names to source values whose values at \
    {Once.namesText cells} are objects of their IR types, with the stored values \
    `{ns ++ `nested ++ `value}` at the scalar cells {Once.namesText scalars}, the program has an \
    initial memory in which these once cells are cold or warm with every source cell empty, and \
    the Clight function `{ns ++ `nested ++ `input}` refines the impure LCNF body of `{f}` at the \
    runtime of depth {depth} (`EndToEnd.OnceCellsCallRefinesAt`). The initializer of each object \
    cell starts with the read of a scalar once cell and builds constructors and boxes after it; \
    its claim `{ns ++ `nested ++ `init}.<c>.init_claim` \
    (`Closing.Input.CalleeEntryReady.onceInitRunsCallRefines`) holds at depth {depth - 1}."

/-- The claim `ns.refines_initial_nested` of the function `f` of the evaluation `evaluation` (of
the record `recordE` under the configuration `configName`, the evaluation `evaluationE`, its facts
`validE` and checks `checksE`), whose body starts with object once reads of closed terms `cᵢ`
whose bodies start with the scalar once read of another closed term and build constructors and
boxes after it (`EndToEnd.constructorsCheck`). The chain of scalar cells below each `cᵢ`
(`Once.scalarCells`, of the same length `n` for every `i`) takes `Once.scalarLevels` with `cᵢ` at
its top under `ns.nested.init.<cᵢ>`, the stored values `ns.nested.value` are those of all the
scalar cells, the claims below `cᵢ` take `Once.scalarRuns` and `cᵢ` the claim
`ns.nested.init.<cᵢ>.init_claim` at depth `n`
(`Closing.Input.CalleeEntryReady.onceInitRunsCallRefines`); `f` takes the declarations of
`Once.objectLevel` at depth `n + 1` under `ns.nested`, the initializer of each read the function
of `cᵢ`, and `Closing.Input.CalleeEntryReady.onceObjectScalarRefines`. The lookups, the shapes,
the checks of the bodies and the separation of the cells are checked by the kernel (`Eq.refl`,
`decide`). The kernel's cost of the theorems, or the zero cost, with the environment of before,
when a step fails, an error, a runtime one included, stops the attempt (the trace class
`CertiLean.kernel` prints the reason) or half of the heartbeats are spent; the attempt runs
with half of the heartbeats left. -/
def Once.addObjectScalarClaim (spent : IO.Ref (Nat × Array StepCost)) (configName : Name)
    (evaluation : Evaluation) (recordE evaluationE validE checksE : Expr) (ns f : Name) :
    Elab.Term.TermElabM KernelCost := do
  let env ← getEnv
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
    -- The object cells of the body and the chain of scalar cells below each.
    let cells := Once.headObjectNames evaluation.functions (← Once.codeOf evaluation f)
    if cells.isEmpty then throwError "{f} starts with no object once read"
    let mut cellChains : Array (List (Name × Expr)) := #[]
    for cell in cells do
      let code ← Once.codeOf evaluation cell.name
      unless (Once.headObjectNames evaluation.functions code).isEmpty do
        throwError "the initializer of {cell.name} reads an object once cell"
      let chain ← Once.scalarCells evaluation cell.name
      if chain.isEmpty then throwError "the initializer of {cell.name} reads no once cell"
      cellChains := cellChains.push chain
    let depth := (cellChains[0]!).length
    unless cellChains.all (·.length == depth) do
      throwError "the scalar chains below the cells of {f} have different lengths"
    let (bits, bitsEq) ← Quote.unquoteSourceIdentifiers (← getConstInfo (ns ++ `evaluation)).value!
    let scopeOf (c : Name) : Name :=
      ns ++ `nested ++ `init ++ .mkSimple (c.componentsRev.head?.map toString |>.getD "")
    -- The scalar levels of each chain, the object cell at its top, and the stored values.
    let mut chains : Array Once.ScalarLevels := #[]
    for cell in cells, chainCells in cellChains do
      let (chain, cost) ← Once.scalarLevels spent configName evaluation recordE evaluationE validE
        checksE bits bitsEq scopeOf cell.name (scopeOf cell.name) chainCells
      kernel := add kernel cost
      chains := chains.push chain
    let scalarNames := chains.toList.flatMap fun chain => chain.cells.map (·.1)
    let some valueMap ← Once.valueMap (chains.toList.flatMap (·.values.toList))
      | throwError "no stored value"
    let valueName := ns ++ `nested ++ `value
    addDefinition valueName (← inferType valueMap) valueMap
      s!"The stored values of the scalar once cells below the object cells of `{f}`: the scalars \
        of the Lean meanings of the closed terms {Once.namesText scalarNames}."
    let valueE := mkConst valueName
    -- The scalar claim of the initializer of each object cell, at depth `depth`.
    let callHead := mkConst ``Closing.Input.CalleeEntryReady.onceInitRunsCallRefines
    let mut claims : Array (Expr × Expr × Expr) := #[]
    for cell in cells, chain in chains do
      let (readValue, innerCells, innerRuns, cost) ←
        Once.scalarRuns evaluation scopeOf chain valueE
      kernel := add kernel cost
      let scope := scopeOf cell.name
      let proof := mkAppN callHead (← Once.levelArguments callHead scope chain.nexts.back!
        (depth - 1) valueE readValue innerCells innerRuns)
      let type ← Core.betaReduce (← inferType proof)
      let name := scope ++ `init_claim
      kernel := add kernel <| ← addTheorem name type proof
        s!"From every world in which the once cells it reads are cold or warm, the initializer of \
          `{cell.name}` refines its body at the runtime of depth {depth} \
          (`EndToEnd.OnceColdCallRefinesAt`)."
      claims := claims.push (mkConst name, type, readValue)
    -- The body at depth `depth + 1`, the initializer of each read the function of its cell.
    let fScope := ns ++ `nested
    let initOfCell (name : Name) : MetaM Expr :=
      return mkApp (mkConst ``Closing.Input.function) (mkConst (scopeOf name ++ `input))
    let (fReads, fNext, cost) ← Once.objectLevel fScope evaluation (← Once.indexOf evaluation f)
      recordE evaluationE validE checksE bits bitsEq (depth + 1) initOfCell
      (configName == ``Config.lp64InlineClosure)
    kernel := add kernel cost
    let head := mkConst ``Closing.Input.CalleeEntryReady.onceObjectScalarRefines
    let inputE := mkConst (fScope ++ `input)
    let readyE := mkConst (fScope ++ `ready)
    let readType := mkApp (mkConst ``Closing.Input.ObjectColdRead) inputE
    let readsE := fReads.map (·.2)
    let readsListE ← mkListLit readType readsE
    let byRead (type : Expr) (extract : Nat → MetaM Expr) : MetaM Expr :=
      withLocalDeclD `read readType fun read => do
        mkLambdaFVars #[read] (← Once.byNameE
          (mkApp2 (mkConst ``Closing.Input.ObjectColdRead.name) inputE read) type
          (← cells.zipIdx.mapM fun (cell, index) => do return (cell.name, ← extract index)))
    let claimType (index : Nat) : MetaM Expr := do
      let some (_, type, _) := claims[index]? | throwError "no claim {index}"
      return type
    let cellNames := cells.map (·.name)
    let cellInput (index : Nat) : Expr := mkConst (scopeOf cellNames[index]! ++ `input)
    let cellEntry := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name)
      (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Clight.Ident) (mkConst ``Clight.Ident))
    let cellsType := mkApp (mkConst ``List [.zero]) cellEntry
    let codeType := mkApp (mkConst ``Code) (mkConst ``Purity.impure)
    let decideAt (arguments : Array Expr) : MetaM Expr := do
      mkDecideProof (← Core.betaReduce (← Once.nextBinder head arguments))
    let refls (arguments : Array Expr) : MetaM Expr := do
      Once.forallMemRefl (← Once.nextBinder head arguments) readsE
    let innerE ← byRead cellsType fun index =>
      return (← claimType index).getAppArgs[3]!.appFn!.appArg!
    let mut arguments := #[inputE,
      mkApp2 (mkConst ``Closing.Input.LineCalleeReady.toCalleeEntryReady) inputE readyE,
      mkApp2 (mkConst ``Closing.Input.LineCalleeReady.calleeBody) inputE readyE,
      mkConst (fScope ++ `links), mkConst (fScope ++ `linked), mkNatLit depth, readsListE, fNext,
      innerE]
    arguments := arguments.push (← mkEqRefl (← Once.nextBinder head arguments).appArg!)
    arguments := arguments.push (← refls arguments)
    arguments := arguments.push (← decideAt arguments)
    arguments := arguments.push (← decideAt arguments)
    arguments := arguments.push (mkConst (fScope ++ `body_ready))
    -- The IR types of the object cells and the stored values of the scalar cells.
    let typeEntry := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name) (mkConst ``Lean.Expr)
    let typePairs := cells.map fun read =>
      mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Name) (mkConst ``Lean.Expr)
        (toExpr read.name) (Once.typeE read)
    arguments := arguments ++ #[← mkListLit typeEntry typePairs, valueE]
    arguments := arguments.push (← Once.forallMemOf (← Once.nextBinder head arguments)
      (← (readsE.zipIdx).mapM fun (read, index) => do
        return (read, ← Module.memAt typeEntry typePairs index)))
    -- The initializers: their declarations, bodies, first reads and cells.
    let initDeclE ← byRead (mkApp (mkConst ``Decl) (mkConst ``Purity.impure)) fun index =>
      return mkApp (mkConst ``Closing.Input.declaration) (cellInput index)
    let initCodeE ← byRead codeType fun index =>
      return mkApp (mkConst ``Closing.Input.code) (cellInput index)
    let initReadE ← byRead (mkApp (mkConst ``LetDecl) (mkConst ``Purity.impure)) fun index =>
      return mkApp2 (mkConst ``Closing.Input.ScalarColdRead.declaration) (cellInput index)
        (mkConst (scopeOf cellNames[index]! ++ `read))
    let initCellE ← byRead (mkConst ``Name) fun index =>
      return toExpr ((cellChains[index]!).getLast?.map (·.1) |>.getD .anonymous)
    let initNextE ← byRead codeType fun index => do
      let some chain := chains[index]? | throwError "no chain {index}"
      return chain.nexts.back!
    let initCellsE ← byRead cellsType fun index =>
      return (← claimType index).getAppArgs[2]!.appFn!.appArg!
    arguments := arguments ++ #[initDeclE, initCodeE, initReadE, initCellE, initNextE, initCellsE]
    -- `inits`: the source run of the body of each initializer, looked up by name.
    let valueType ← mkArrow (mkConst ``Name) (mkConst ``CertiLean.Runtime.Value)
    let runType ← Once.runType
    let initsType ← Once.nextBinder head arguments
    let runOf ← withLocalDeclD `inits initsType fun inits => do
      forallBoundedTelescope (← Once.nextBinder head (arguments.push inits)) (some 3)
        fun binders found => do
          let #[value, read, _] := binders | throwError "no source run of an initializer"
          mkLambdaFVars #[value, read] found.appArg!.appArg!
    let runEntry := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name) runType
    let runsOf (value : Expr) : MetaM Expr := do
      mkListLit runEntry (cells.zip readsE |>.map fun (cell, read) =>
        mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Name) runType (toExpr cell.name)
          (runOf.beta #[value, read]))
    let initsE ← withLocalDeclD `value valueType fun value => do
      let runs ← runsOf value
      mkLambdaFVars #[value] (← withLocalDeclD `name (mkConst ``Name) fun name => do
        mkLambdaFVars #[name] (← mkAppM ``List.lookup #[name, runs]))
    arguments := arguments.push initsE
    let foundE ← forallBoundedTelescope (← Once.nextBinder head arguments) (some 1)
      fun binders body => do mkLambdaFVars binders (← Once.forallMemRefl body readsE)
    arguments := arguments.push foundE
    let atE ← withLocalDeclD `value valueType fun value => do
      let runs ← runsOf value
      let lookupAt := mkConst ``Closing.Input.ObjectColdRead.lookup_initsAt
      let names ← Once.nextBinder lookupAt #[inputE, runType, readsListE, runs]
      mkLambdaFVars #[value]
        (mkAppN lookupAt #[inputE, runType, readsListE, runs, ← mkEqRefl names.appArg!])
    arguments := arguments.push atE
    arguments := arguments.push (← refls arguments)
    arguments := arguments.push (← refls arguments)
    -- The scalar claims of the initializers and the facts of their bodies.
    arguments := arguments.push (← Once.forallMemOf (← Once.nextBinder head arguments)
      (readsE.zip (claims.toList.map (·.1))))
    arguments := arguments.push (← decideAt arguments)
    arguments := arguments.push (← decideAt arguments)
    arguments := arguments.push (← refls arguments)
    arguments := arguments.push (← refls arguments)
    let storedBinder ← Once.nextBinder head arguments
    let (_, storedP) ← Once.memBinder storedBinder
    arguments := arguments.push (← Once.forallMemOf storedBinder
      (← (readsE.zip (claims.toList.map (·.2.2))).mapM fun (read, readValue) => do
        let exists_ ← whnfR (storedP.beta #[read])
        let #[α, predicate] := exists_.getAppArgs | throwError "no existential"
        let scalar := readValue.appArg!
        let equation := (predicate.beta #[scalar]).headBeta
        return (read, mkApp4 (mkConst ``Exists.intro [← getLevel α]) α predicate scalar
          (← mkEqRefl equation.appArg!))))
    arguments := arguments.push (← decideAt arguments)
    arguments := arguments.push (← refls arguments)
    arguments := arguments.push (← Once.forallMemOf (← Once.nextBinder head arguments)
      (← (readsE.zip cells).mapM fun (read, cell) => do
        return (read, ← Once.okRefl (mkApp (mkConst ``EmitC.Direct.ofImpureType)
          (Once.typeE cell)) (mkConst ``EmitC.Surface.CType.leanObjectPointer))))
    arguments := arguments.push
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    let proof := mkAppN head arguments
    let type ← Core.betaReduce (← inferType proof)
    let statement := mkAppN type.getAppFn (type.getAppArgs.set! 1 (mkNatLit (depth + 1)))
    kernel := add kernel <| ← addTheorem (ns ++ `refines_initial_nested) statement proof
      (Once.refinesObjectScalarDoc ns f (cells.map (·.name)) scalarNames (depth + 1))
    return kernel
  tryCatchRuntimeEx (withTheReader Core.Context bounded attempt) fun e => do
    setEnv env
    trace[CertiLean.kernel] "no {ns ++ `refines_initial_nested}: {e.toMessageData}"
    return {}

/-- The claim of the once route from the initial memory with no premise left: the claim of the
closed terms that the body reads (`Once.addInitialClosedClaim`, `ns.refines_initial_closed`), else
the claim of a closed term whose initializer reads other once cells (`Once.addNestedInitialClaim`,
`ns.refines_initial_nested`). At the cold claim of an object once read (`Once.objectCold`), the cold
claim at the initializer of its closed term instead (`Once.addObjectInitClaim`,
`ns.refines_cold_closed`), else the claim of closed terms whose initializers read object once cells
(`Once.addObjectNestedClaim`, `ns.refines_initial_nested`), else the claim of closed terms whose
initializers start with a scalar once read (`Once.addObjectScalarClaim`,
`ns.refines_initial_nested`), else the claim from the caller worlds that place the ground statics
that the initializer of its closed term reads (`Once.addObjectStaticClaim`,
`ns.refines_static_closed`). The kernel's cost, the zero cost when none is added. -/
def Once.addNoPremiseClaim (spent : IO.Ref (Nat × Array StepCost)) (configName : Name)
    (evaluation : Evaluation) (recordE evaluationE validE checksE : Expr) (ns f : Name)
    (reads : List Name) : Elab.Term.TermElabM KernelCost := do
  if Once.objectCold (← getEnv) (ns ++ `refines_cold) then
    let closed ← Once.addObjectInitClaim configName evaluation recordE evaluationE validE checksE
      ns f reads
    if (← getEnv).contains (ns ++ `refines_initial_closed) then return closed
    let nested ← Once.addObjectNestedClaim configName evaluation recordE evaluationE validE
      checksE ns f
    if (← getEnv).contains (ns ++ `refines_initial_nested) then return nested
    let mixed ← Once.addObjectScalarClaim spent configName evaluation recordE evaluationE validE
      checksE ns f
    if (← getEnv).contains (ns ++ `refines_initial_nested) then return mixed
    return ← Once.addObjectStaticClaim configName evaluation recordE evaluationE validE checksE ns
      f reads
  let closed ← Once.addInitialClosedClaim spent configName evaluation recordE evaluationE validE
    checksE ns f reads
  if (← getEnv).contains (ns ++ `refines_initial_closed) then return closed
  Once.addNestedInitialClaim spent configName evaluation recordE evaluationE validE checksE ns f
    reads

end CertiLean.Tactic.Certify

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Tactic.Certify.Contract.Nodes
public meta import CertiLean.EndToEnd.Certify.Payload
public meta import CertiLean.Tactic.Certify.Diagnostics
public meta import CertiLean.Tactic.Certify.Labeled

public import CertiLean.Contract.FilteredInput
public import CertiLean.Runtime.Header.Inline.CallSite
public import CertiLean.Tactic.Certify.Contract.Nodes
public import CertiLean.Tactic.Certify.Labeled
public import CertiLean.Tactic.Certify.Module
public import CertiLean.Tactic.Certify.ReturnEquation
public import CertiLean.ToClight.Identifier

/-!
# The call route of `certify`

A generated body that calls internal functions of its C file has no route through the readiness
checks. `certify` builds, for the function `f` and each function it reaches by calls, in the order
in which the callees come first, the theorem that the call of the Clight function on the Clight
values of the scalars of every argument `a` `Computes` the Clight value of the scalar of the Lean
function on `a` (`Runtime.Header.Inline.computes_of_callsReturn`), from the derivation of
`Runtime.Header.Inline.CallsReturn` that `callsReturn` builds node by node from the actual lowered
body:

* `sequence`, `label`, `skip` and `setTemp` follow the statement;
* a call `r = g(args)` takes the `CallTarget` of `g` from the definitions of the program
  (`Closing.Input.function_mem`, `Program.Certificate.definitionNamesNodup`), the
  arguments from the values of the variables and temporaries, and the `Computes` of `g` from
  the theorem of `g`, built before (a `USize` literal argument below `2 ^ 32` is the numeral of
  its word, and the values are transported along `USize.toUInt64_ofNat`, `argumentsTo`); when `g` is a function of `lean.h` whose body the lowered C
  file takes from `UIntHeaderClight.definitions` (`ToClight.headerBodies`, a `HeaderNode`), the
  `CallTarget` is from `Closing.Input.lowered_function_mem` and the `Computes` of `g` is the
  theorem of its header row (`headerComputes`); when `g` is `lean_unsigned_to_nat`, which the C
  file calls for a `Nat` literal and the header of the program defines (an instruction node,
  `Calls.instructionNodes`), they are `Closing.Input.unsignedToNat_mem` and
  `Closing.Input.unsignedToNat_computes`, and the result is the tagged `Nat` of the literal
  (`taggedNat?`);
* an assignment `x = e` to a local variable of a scalar type (`CallsReturn.assign`) or of a
  pointer type, such as the `lean_object *` locals of a `decide` root that calls header functions
  (`CallsReturn.assignDeclared`), and a branch on a condition whose truth value the arguments
  decide follow the values;
* a `goto`, the jump to a join point, continues at the statements from its label
  (`CallsReturn.goto`, `ClosureRoute.labeled?`);
* `return e` is checked by `execStmt?`; when the value of `e` is the Clight value of a Lean term
  that is not `f x` by `Eq.refl` (the compiler simplified the body of `f`), the equation of the
  two is proved by `simp` (`returnEquation`) and the derivation is transported along it.

The values are tracked as Clight values of Lean terms (`Entry`). Each other premise is `Eq.refl`,
which the kernel checks. The `Bool` and enumeration parameters are split into their constructors
first (`casesProve`), so that the branches on them are decided. When there are many
constructors, one derivation for all of them comes first (`wholeDerivation?`): a body that only
passes its enumerations on, such as `x == y` or a chain of such tests, needs no split.
`totalCorrect_of_computes_silent` gives total correctness for `f` from its `Computes` theorem at the
runtime interface with no external call (`Calls.silentTotal`).
-/

public section

namespace CertiLean.Tactic.Certify.Calls

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Runtime.Header.Inline

meta section

private def capabilityMiss : Name := `CertiLean.Calls.outsideDerivation

/-- A capability miss of the symbolic call proof, not an error in its checked inputs. -/
def outsideDerivation (reason : MessageData) : MetaM α :=
  Lean.throwError (.tagged capabilityMiss reason)

/-- Run optional proof search. An untagged error, including a malformed header theorem, is fatal. -/
def optionalDerivation (action : MetaM α) : MetaM (Option α) := do
  try return some (← action)
  catch error =>
    if !error.isRuntime && !error.isInterrupt then
      if let .error _ message := error then
        if message.kind == capabilityMiss then return none
    throw error

mutual
/-- The identifiers of the functions a statement calls, in order, or the first form of call that
is not a call of a global variable, or a builtin. -/
partial def statementCalls : Clight.Statement → Except String (List Clight.Ident)
  | .call _ (.variable identifier _) _ => .ok [identifier]
  | .call .. => .error "a call through an expression other than a global variable"
  | .builtin .. => .error "a builtin"
  | .sequence first second | .loop first second | .ifThenElse _ first second => do
    return (← statementCalls first) ++ (← statementCalls second)
  | .switch _ cases => labeledCalls cases
  | .label _ body => statementCalls body
  | _ => .ok []

/-- `statementCalls` of labeled statements. -/
partial def labeledCalls : Clight.LabeledStatements → Except String (List Clight.Ident)
  | .nil => .ok []
  | .cons _ statement tail => do return (← statementCalls statement) ++ (← labeledCalls tail)
end

/-- A function of the call graph: its Lean declaration, its index among the definitions of the
evaluation, its Clight function and identifier, the input `Closing.Input` of its definition, its
scalar signature, the name of its `Computes` theorem and, for a root with erased parameters
(`Certify.withErasedParameters`), its Lean function, its erased parameters and its slots. -/
structure Node where
  name : Name
  index : Nat
  function : Clight.Function
  identifier : Clight.Ident
  input : Expr
  signature : Certify.ScalarSignature
  computes : Name
  /-- The Lean function of the node on the Lean values of its parameters that are not erased:
  the declaration, or `fun x₁ ... => f ...` over the erased parameters `erased`. -/
  lean : Expr := mkConst name
  /-- The erased parameters (local variables that the theorems of the node quantify). -/
  erased : Array Expr := #[]
  /-- For each parameter of the Clight function, whether it is erased (its argument is
  `erasedArgument`); empty when none is. -/
  slots : List Bool := []

/-- The signature of a root with erased parameters (`Certify.withErasedParameters`): its scalar
signature over the parameters that are not erased, its Lean function, its erased parameters and
its slots (the fields of `Node`). -/
structure RootSignature where
  signature : Certify.ScalarSignature
  lean : Expr
  erased : Array Expr
  slots : List Bool

/-- The signature of the auxiliary `f._redArg` (the name `declName`) of the root `f` (the name
`rootName`) with the impure parameters `parameters`, when `Compiler.LCNF.Decl.reduceArity`, which
drops the unused parameters of `f`, drops exactly its erased parameters: the scalar signature,
Lean function and erased parameters of the root, without erased slots. -/
def RootSignature.reducedArity? (root : RootSignature) (rootName declName : Name)
    (parameters : List (Param .impure)) : Option RootSignature :=
  let rows := parameters.filterMap (ScalarRow.ofImpureType? ·.type)
  if declName == rootName ++ `_redArg && root.slots.any id && rows.length == parameters.length &&
      rows == root.signature.scalars.toList.map LeanScalar.impureRow then
    some { root with slots := [] }
  else none

/-- The signature of the auxiliary `g._redArg` (the name `declName`, which is no declaration) of a
definition `g`, with the impure parameters `parameters`, when `Compiler.LCNF.Decl.reduceArity` drops
parameters of `g` that its body does not use: the scalar signature of the kept parameters (those
named as `parameters` without their numeric suffixes, in order) and the Lean function
`fun x₁ ... => g ...`, which applies `g` to the kept parameters and to `default` at each dropped
one, without erased parameters or slots; or why there is none: `declName` is not such an auxiliary,
`g` is universe polymorphic, the names of `parameters` are not those of parameters of `g`, a dropped
parameter has no `Inhabited` instance, a type depends on a dropped parameter, or the kept parameters
have no scalar signature (`parameterSignatureOf?`). The `Computes` theorem of the node checks this
function against the Clight body of the auxiliary, and the total of a caller checks its Lean value
against `g`. The parameter `_dummy : lcVoid` that the compiler gives an auxiliary that keeps no
parameter of `g` is not one: its C function has no parameter. -/
def reducedAuxiliarySignature? (declName : Name) (parameters : List (Param .impure)) :
    MetaM (Except String RootSignature) := do
  let parameters := parameters.filter (!·.type.isConstOf ``lcVoid)
  let notDeclaration := s!"{declName} is not a declaration"
  let .str g "_redArg" := declName | return .error notDeclaration
  let some info := (← getEnv).find? g | return .error notDeclaration
  unless info.levelParams.isEmpty do
    return .error s!"{notDeclaration}, and {g} is universe polymorphic"
  -- The compiler suffixes the binder names of the parameters with numbers (`x.11`).
  let rec strip : Name → Name
    | .num pre _ => strip pre
    | name => name
  let names := parameters.map (strip ·.binderName.eraseMacroScopes)
  let split : Except String (Expr × Expr) ← forallTelescope info.type fun xs result => do
    let mut rest := names
    let mut kept := #[]
    let mut dropped := #[]
    let mut arguments := #[]
    for x in xs do
      let decl ← x.fvarId!.getDecl
      if dropped.any (decl.type.containsFVar ·.fvarId!) then
        return .error s!"the type of the parameter {decl.userName} of {g} depends on a \
          parameter that {declName} drops"
      if rest.head? == some decl.userName.eraseMacroScopes then
        rest := rest.drop 1
        kept := kept.push x
        arguments := arguments.push x
      else
        -- No record: the answer below says that there is no instance.
        let some value ← try some <$> mkAppOptM ``Inhabited.default #[decl.type, none]
            catch _ => pure none
          | return .error s!"the parameter {decl.userName} of {g}, which {declName} drops, has \
              no Inhabited instance"
        dropped := dropped.push x
        arguments := arguments.push value
    unless rest.isEmpty do
      return .error s!"the parameters of {declName} are not parameters of {g}"
    if dropped.any (result.containsFVar ·.fvarId!) then
      return .error s!"the result type of {g} depends on a parameter that {declName} drops"
    return .ok (← mkLambdaFVars kept (mkAppN (mkConst g) arguments),
      ← mkForallFVars kept result)
  let (fn, type) ← match split with
    | .ok split => pure split
    | .error reason => return .error reason
  let signature ← match ← parameterSignatureOf? fn type parameters with
    | .ok signature => pure signature
    | .error reason => return .error reason
  match ← signature.scalarSignature? with
  | .ok signature => return .ok { signature, lean := fn, erased := #[], slots := [] }
  | .error reason => return .error reason

/-- The Clight function `Closing.Input.function input` of a node. -/
def Node.functionE (node : Node) : Expr := mkApp (mkConst ``Closing.Input.function) node.input

/-- A function of `lean.h` whose body the lowered C file takes from `UIntHeaderClight.definitions`
(`ToClight.headerBodies`): its identifier, its lowered Clight function, the header row of its
symbol, the identifiers of the C names of its body (`UIntHeaderClight.Definition.names`, in
order), the proof of
`(identifier, .function (.internal function)) ∈ program.input.definitions`
(`Closing.Input.lowered_function_mem`), and whether it is a conversion to `Nat`
(`conversionNodes`): a narrow conversion `lean_uintN_to_nat`, whose row names the Lean function
that calls it, its symbol and `Clight1Literal.callsRefine_uintToNat`, or `lean_usize_to_nat`
(`usize`), whose function is the header's (`Closing.Input.usizeToNat_mem`) and whose row names
`Clight1Literal.callsRefine_usizeToNat`, or `lean_uint64_to_nat` (`uint64`), whose body the
lowered file takes from `UIntHeaderClight.uint64ToNatDefinition` and whose row names
`Clight1Literal.callsRefine_uint64ToNat`. An instruction node (`instructionNodes`) is a function
of the header of the program that the C file calls for an instruction: its member is about the
input of the call route (`Closing.Input.unsignedToNat_mem input`), which the theorem of its row
takes at its parameter of type `Closing.Input` (`headerApplication`). A node at the dispatcher
(`Calls.dispatcherNodes`) gives the arguments of the parameters of its row's theorem that the
route does not find by type in `premises`, by parameter name, each from the type of its parameter
(a structure of identifiers, a `CallTarget` of a function its body calls, a runtime layer). -/
structure HeaderNode where
  identifier : Clight.Ident
  function : Clight.Function
  row : Header.Row
  identifiers : List Clight.Ident
  member : Expr
  conversion : Bool := false
  usize : Bool := false
  uint64 : Bool := false
  premises : List (Name × (Expr → MetaM Expr)) := []

/-- The proof of `domain` by a hypothesis of the local context whose type is `domain` up to
definitional equality: the premise of a header node that the `Computes` theorem of the route
takes as a hypothesis on its runtime interface (`computesTheoremAt` with `runtimePremises`). -/
def assumptionProof (domain : Expr) : MetaM Expr := do
  let domain ← instantiateMVars domain
  for declaration in ← getLCtx do
    unless declaration.isImplementationDetail do
      if ← isDefEq declaration.type domain then return declaration.toExpr
  throwError "no hypothesis of the runtime interface proves {← ppExpr domain}"

/-- The positions in `evaluation` of the bodies that the routes of its definition `index` take:
`index` and the definitions it reaches by the full applications of their impure bodies
(`Module.members?`). A body of the recording that `index` does not reach, such as the initializer
of a closed term it reads, is not among them. -/
def reach (evaluation : Evaluation) (index : Nat) : List Nat :=
  (Module.members? evaluation index).getD [index]

/-- The positions of every definition of `evaluation`: the scope of the call route, whose call
graph (`callOrder`) follows the calls of the lowered bodies and takes the header nodes first. -/
def everyIndex (evaluation : Evaluation) : List Nat :=
  List.range evaluation.definitions.length

/-- The Lean functions, without repetitions, that the impure bodies of the definitions of
`evaluation` at the positions `scope` call (`Module.codeCalls`) and whose entries in
`evaluation.functions` call the C function `symbol` (the call mode `standardExtern symbol`). -/
def externCallers (evaluation : Evaluation) (scope : List Nat) (symbol : String) : List Name :=
  let called := scope.flatMap fun index => match evaluation.definitions[index]? with
    | some definition => match definition.declaration.value with
      | .code code => Module.codeCalls code
      | _ => []
    | none => []
  let callsSymbol (name : Name) : Bool := match evaluation.functions.lookup name with
    | some { callMode := .standardExtern cName, .. } => cName == symbol
    | _ => false
  (called.filter callsSymbol).eraseDups

/-- Classify an arithmetic call by the canonical source name of its callee.
Testing the one callee for membership and canonicalizing it once is equivalent
to filtering every extern name for each kind, including for aliases. -/
def arithmeticCall? {α : Type} (kinds : List α) (source : α → Name) :
    Code .impure → Option (α × Name)
  | .let declaration _ => match declaration.value with
    | .fap name _ =>
        if Source.externNames.contains name then
          let target := Source.canonical name
          (kinds.find? fun kind => target == source kind).map (·, name)
        else none
    | _ => none
  | _ => none

/-- Whether the Lean function `caller`, which a body calls through the C symbol of the header
row of `function`, is `function` or an alias of it: a definition with a Lean body (such as a user
`@[extern "lean_uint32_add"] def`), with no universe parameters, like `function`, whose constant
is definitionally equal to `function` at the default transparency. The row's theorem is about
`function`, and the theorems over the node state the Lean value of `function`, which the kernel
checks against the caller's; a caller with another body, or none, is no alias. -/
def aliasOf (function caller : Name) : MetaM Bool := do
  if caller == function then return true
  let env ← getEnv
  let some info := env.find? caller | return false
  let some target := env.find? function | return false
  unless info.hasValue && info.levelParams.isEmpty && target.levelParams.isEmpty do
    return false
  try
    withoutModifyingState <| withTransparency .default <|
      isDefEq (mkConst caller) (mkConst function)
  catch error =>
    stepFails (caller.str "alias") error
    return false

/-- The header nodes of the internal functions of the lowered file of `evaluation` whose symbol
is in `UIntHeaderClight.definitions` or `strictDefinitions`, or is the symbol `lean_uintN_of_nat_mk` of an `ofBitVec`
body (`OfNatClight.ofBitVecDefinitions`, which `ToClight.ofBitVecUnitDefinitions` lowers): one for
each row that `rowsOf` gives for the symbol, over the identifiers
`LP64ClightContext.sourceIdentifier` of their C names, with the membership proofs over `input`, a
`Closing.Input` of `evaluation`. -/
def bodyNodes (evaluation : Evaluation) (input : Expr) (rowsOf : String → MetaM (List Header.Row)) :
    MetaM (List HeaderNode) := do
  let mut nodes := #[]
  for definition in UIntHeaderClight.definitions ++ UIntHeaderClight.strictDefinitions ++
      OfNatClight.ofBitVecDefinitions do
    let identifier := LP64ClightContext.sourceIdentifier definition.symbol
    let some (.function (.internal function)) := evaluation.lowered.definitions.lookup identifier
      | continue
    for row in ← rowsOf definition.symbol do
      let found ← mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Clight.GlobDef)
        (quote (Clight.GlobDef.function (.internal function))))
      nodes := nodes.push {
        identifier, function, row
        identifiers := definition.names.map LP64ClightContext.sourceIdentifier
        member := mkAppN (mkConst ``Closing.Input.lowered_function_mem)
          #[input, quote identifier, quote function, found, ← mkEqRefl (mkConst ``Bool.false)] }
  return nodes.toList

/-- The header nodes (`bodyNodes`) of the symbols with a header row in `rows` whose function is, or
has as an alias (`aliasOf`), every Lean function that the bodies of `evaluation` at the positions
`scope` call through the symbol (`externCallers`), at the first such row. -/
def headerNodes (rows : Array Header.Row) (evaluation : Evaluation) (scope : List Nat)
    (input : Expr) : MetaM (List HeaderNode) :=
  bodyNodes evaluation input fun symbol => do
    let callers := externCallers evaluation scope symbol
    for row in rows do
      if row.symbol == symbol && (← callers.allM (aliasOf row.function)) then return [row]
    return []

end

/-- The program of every input defines `lean_usize_to_nat` (at its LP64 identifier) as the
function `Clight1Literal.usizeToNatFunctions` gives for `name`: the header's `lean_usize_to_nat`
(`Clight1.LiteralRuntimeHeader.InlineBoundaryCertificate.usizeToNatMember`, from the header of either
stage, `Closing.Input.headerCertificates`), which the assembled program keeps
(`Program.Certificate.headerDefinition_mem`). The lowered file does not define it
(`ToClight.headerFunctionNames`). -/
theorem _root_.CertiLean.EndToEnd.Closing.Input.usizeToNat_mem (input : Closing.Input)
    {name : Name} {function : Clight.Function}
    (found : Concrete.Runtime.Clight1Literal.usizeToNatFunctions name = some function) :
    (LP64ClightContext.sourceIdentifier "lean_usize_to_nat", .function (.internal function)) ∈
      input.program.input.definitions := by
  obtain ⟨header⟩ := input.headerCertificates.2
  rw [Concrete.Runtime.Clight1Literal.usizeToNatFunctions_eq header
    (Concrete.Runtime.Clight1Literal.canonical_of_usizeToNatFunctions found)] at found
  cases found
  rw [Concrete.Runtime.Clight1Literal.sourceIdentifier_usizeToNat header]
  exact input.programCertificate.headerDefinition_mem header.inline.usizeToNatMember

meta section

/-- The header nodes of the conversions to `Nat` that the bodies of `evaluation` at the positions
`scope` call (`externCallers`), with the membership proofs over `input`. The narrow conversions
`lean_uint8_to_nat`, `lean_uint16_to_nat` and `lean_uint32_to_nat` of the lowered file
(`UIntHeaderClight.toNatDefinitions`): one for each Lean function that calls the symbol and whose
conversion body over `LP64ClightContext.sourceIdentifier` (`Clight1Literal.uintToNatFunctions`, at
`UIntN.toNat` and its alias `UIntN.toBitVec`) is the lowered function. Then `lean_usize_to_nat`,
which the header defines (`Closing.Input.usizeToNat_mem`): one for each Lean function that calls it
and has its function (`Clight1Literal.usizeToNatFunctions`, at `USize.toNat` and its alias
`USize.toBitVec`; `HeaderNode.usize`), whose link covers the small branch only (a source step
with `n.toNat < smallNatBound lean64`, `Source.Model.Prim.usizeToNat`). Then `lean_uint64_to_nat`
of the lowered file (`UIntHeaderClight.uint64ToNatDefinition`): one for each Lean function that
calls it and whose body over `LP64ClightContext.sourceIdentifier`
(`Clight1Literal.uint64ToNatFunctions`, at `UInt64.toNat` and its alias `UInt64.toBitVec`;
`HeaderNode.uint64`) is the lowered function, whose link covers the small branch only
(`Source.Model.Prim.uint64ToNat`). They have no header row; each is a conversion
(`HeaderNode.conversion`), linked by `Header.ExternLink`. -/
def conversionNodes (evaluation : Evaluation) (scope : List Nat) (input : Expr) :
    MetaM (List HeaderNode) := do
  let mut nodes := #[]
  for definition in UIntHeaderClight.toNatDefinitions do
    let identifier := LP64ClightContext.sourceIdentifier definition.symbol
    let some (.function (.internal function)) := evaluation.lowered.definitions.lookup identifier
      | continue
    for caller in externCallers evaluation scope definition.symbol do
      let some converted := CompCert.V318.Concrete.Runtime.Clight1Literal.uintToNatFunctions
          LP64ClightContext.sourceIdentifier caller
        | continue
      unless quote converted == quote function do continue
      let found ← mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Clight.GlobDef)
        (quote (Clight.GlobDef.function (.internal function))))
      nodes := nodes.push {
        identifier, function, conversion := true
        row := { function := caller, symbol := definition.symbol
                 computes := ``CompCert.V318.Concrete.Runtime.Clight1Literal.callsRefine_uintToNat }
        identifiers := definition.names.map LP64ClightContext.sourceIdentifier
        member := mkAppN (mkConst ``Closing.Input.lowered_function_mem)
          #[input, quote identifier, quote function, found, ← mkEqRefl (mkConst ``Bool.false)] }
  let symbol := LiteralInlineClight.usizeToNatName
  let identifier := LP64ClightContext.sourceIdentifier symbol
  for caller in externCallers evaluation scope symbol do
    let some function := CompCert.V318.Concrete.Runtime.Clight1Literal.usizeToNatFunctions caller
      | continue
    let found ← mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Clight.Function)
      (quote function))
    nodes := nodes.push {
      identifier, function, conversion := true, usize := true
      row := { function := caller, symbol
               computes := ``CompCert.V318.Concrete.Runtime.Clight1Literal.callsRefine_usizeToNat }
      identifiers := []
      member := mkAppN (mkConst ``Closing.Input.usizeToNat_mem)
        #[input, toExpr caller, quote function, found] }
  let definition := UIntHeaderClight.uint64ToNatDefinition
  let identifier := LP64ClightContext.sourceIdentifier definition.symbol
  if let some (.function (.internal function)) := evaluation.lowered.definitions.lookup identifier
  then
    for caller in externCallers evaluation scope definition.symbol do
      let some converted :=
          CompCert.V318.Concrete.Runtime.Clight1Literal.uint64ToNatFunctions caller
        | continue
      unless quote converted == quote function do continue
      let found ← mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Clight.GlobDef)
        (quote (Clight.GlobDef.function (.internal function))))
      nodes := nodes.push {
        identifier, function, conversion := true, uint64 := true
        row := { function := caller, symbol := definition.symbol
                 computes := ``CompCert.V318.Concrete.Runtime.Clight1Literal.callsRefine_uint64ToNat }
        identifiers := definition.names.map LP64ClightContext.sourceIdentifier
        member := mkAppN (mkConst ``Closing.Input.lowered_function_mem)
          #[input, quote identifier, quote function, found, ← mkEqRefl (mkConst ``Bool.false)] }
  return nodes.toList

/-- Header rows and conversions called by the bodies in `scope`. A counted module can
also include the bodies of closures and explicit roots, beyond full applications of its entry.
Only actual calls at the matching C symbol contribute links (`externCallers`). -/
def headersIn (evaluation : Evaluation) (scope : List Nat) (input : Expr) :
    MetaM (List HeaderNode) := do
  let headers ← bodyNodes evaluation input fun symbol => do
    let called := (externCallers evaluation scope symbol).filter fun function =>
      (Source.rowOf? function).any (·.symbol == symbol)
    return called.map fun function =>
      { function, symbol, computes := ``CompCert.V318.Concrete.Runtime.Header.computes_of_rowCall? }
  return headers ++ (← conversionNodes evaluation scope input)

/-- The line and callee routes take the header nodes of the entry and the bodies it
reaches by full applications. Unrelated bodies of the recording contribute no links. -/
def lineHeaders (evaluation : Evaluation) (index : Nat) (input : Expr) :
    MetaM (List HeaderNode) :=
  headersIn evaluation (reach evaluation index) input

/-- The type `Name × Clight.Function` of the links of `Closing.Input.linkedFunctions`. -/
def linkType : Expr :=
  mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Name) (mkConst ``Clight.Function)

/-- The proof of `some header.function = some header.function`, quoted, which the kernel checks
against a lookup of the function. -/
def HeaderNode.lookup (header : HeaderNode) : Expr :=
  let functionType := mkConst ``Clight.Function
  mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) functionType)
    (mkApp2 (mkConst ``Option.some [0]) functionType (quote header.function))

/-- The links `(header.row.function, header.function)` of `headers`, quoted as a list, and the
proof that each is the function of the row of its name over an injective naming
(`∀ link ∈ links, Header.HeaderLink link.1 link.2`, by `Header.headerLinks_cons` and
`Header.HeaderLink.of_headerFunctions` at the naming `LP64ClightContext.sourceIdentifier` of the
lowering, injective by `LP64ClightContext.sourceIdentifier_injective`, whose lookup the kernel
checks). When a header is a conversion (`conversionNodes`), the proof is
`∀ link ∈ links, Header.ExternLink link.1 link.2` instead, by `Header.externLinks_cons`: a row
link on the left, a narrow conversion in the middle by the lookup
`Clight1Literal.uintToNatFunctions LP64ClightContext.sourceIdentifier` and `lean_usize_to_nat`
(`HeaderNode.usize`) on the right by the lookup `Clight1Literal.usizeToNatFunctions` (the left
case of the last disjunction of `Header.ExternLink`), and `lean_uint64_to_nat`
(`HeaderNode.uint64`) by the lookup `Clight1Literal.uint64ToNatFunctions` (its right case), which
the kernel checks. -/
def headerLinks (headers : List HeaderNode) : MetaM (Expr × Expr) := do
  let functionType := mkConst ``Clight.Function
  let optionType := mkApp (mkConst ``Option [0]) functionType
  let extern := headers.any (·.conversion)
  let mut links := mkApp (mkConst ``List.nil [0]) linkType
  let mut linked := mkConst ``CompCert.V318.Concrete.Runtime.Header.headerLinks_nil
  if extern then
    linked := mkApp2 (mkConst ``CompCert.V318.Concrete.Runtime.Header.externLinks_of_headerLinks)
      links linked
  for header in headers.reverse do
    let name := toExpr header.row.function
    let function := quote header.function
    let row := mkAppN
      (mkConst ``CompCert.V318.Concrete.Runtime.Header.HeaderLink.of_headerFunctions)
      #[name, function, mkConst ``LP64ClightContext.sourceIdentifier,
        mkConst ``LP64ClightContext.sourceIdentifier_injective, header.lookup]
    if extern then
      let rowLink := mkApp2 (mkConst ``CompCert.V318.Concrete.Runtime.Header.HeaderLink) name
        function
      let conversionLink := mkApp3 (mkConst ``Eq [1]) optionType
        (mkApp2 (mkConst ``CompCert.V318.Concrete.Runtime.Clight1Literal.uintToNatFunctions)
          (mkConst ``LP64ClightContext.sourceIdentifier) name)
        (mkApp2 (mkConst ``Option.some [0]) functionType function)
      let usizeLink := mkApp3 (mkConst ``Eq [1]) optionType
        (mkApp (mkConst ``CompCert.V318.Concrete.Runtime.Clight1Literal.usizeToNatFunctions) name)
        (mkApp2 (mkConst ``Option.some [0]) functionType function)
      let uint64Link := mkApp3 (mkConst ``Eq [1]) optionType
        (mkApp (mkConst ``CompCert.V318.Concrete.Runtime.Clight1Literal.uint64ToNatFunctions) name)
        (mkApp2 (mkConst ``Option.some [0]) functionType function)
      let wideLink := mkApp2 (mkConst ``Or) usizeLink uint64Link
      let externLink := mkApp2 (mkConst ``Or) conversionLink wideLink
      let head := if header.usize then
          mkApp3 (mkConst ``Or.inr) rowLink externLink
            (mkApp3 (mkConst ``Or.inr) conversionLink wideLink
              (mkApp3 (mkConst ``Or.inl) usizeLink uint64Link header.lookup))
        else if header.uint64 then
          mkApp3 (mkConst ``Or.inr) rowLink externLink
            (mkApp3 (mkConst ``Or.inr) conversionLink wideLink
              (mkApp3 (mkConst ``Or.inr) usizeLink uint64Link header.lookup))
        else if header.conversion then
          mkApp3 (mkConst ``Or.inr) rowLink externLink
            (mkApp3 (mkConst ``Or.inl) conversionLink wideLink header.lookup)
        else mkApp3 (mkConst ``Or.inl) rowLink externLink row
      linked := mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.Header.externLinks_cons)
        #[name, function, links, head, linked]
    else
      linked := mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.Header.headerLinks_cons)
        #[name, function, links, row, linked]
    links := mkApp3 (mkConst ``List.cons [0]) linkType
      (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Name) functionType name function) links
  return (links, linked)

/-- The proof `linked` that `headerLinks headers` gives for the links `links`, as the proof of
`∀ link ∈ links, Header.ExternLink link.1 link.2` that the line and callee routes take: `linked`
itself when a header is a conversion, and `Header.externLinks_of_headerLinks` of it
otherwise. -/
def externLinked (headers : List HeaderNode) (links linked : Expr) : Expr :=
  if headers.any (·.conversion) then linked
  else mkApp2 (mkConst ``CompCert.V318.Concrete.Runtime.Header.externLinks_of_headerLinks) links
    linked

/-- The proof of `∀ link ∈ [], Header.ExternLink link.1 link.2` that the line and callee routes
take with no link: `Header.externLinks_of_headerLinks` of `Header.headerLinks_nil`. -/
def externLinksNil : Expr :=
  externLinked [] (mkApp (mkConst ``List.nil [0]) linkType)
    (mkConst ``CompCert.V318.Concrete.Runtime.Header.headerLinks_nil)

/-- The call target of `header` in a module over `program` whose map `functions` maps the row's
function to `header.function` (`CallTarget`; the kernel checks the lookup), with the distinct
definition names `namesNodup` of the program. -/
def HeaderNode.target (header : HeaderNode) (program functions namesNodup : Expr) : Expr :=
  mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.CallTarget.mk)
    #[program, functions, toExpr header.row.function, quote header.identifier,
      quote header.function, header.lookup, header.member, namesNodup]

/-- The callees of the full applications with arguments at the `let`s of the body `code`, in
every arm of its `cases`, in the bodies of its join points and local functions and after its
stores and reference-count nodes, that no header of `headers` names, each once: the calls for
which a call table of the header targets has no target. -/
partial def untargetedCallees (headers : List HeaderNode) : Code .impure → List Name
  | .let declaration next =>
      let rest := untargetedCallees headers next
      match declaration.value with
      | .fap name arguments =>
          if !arguments.isEmpty && !headers.any (·.row.function == name) && !rest.contains name
          then name :: rest else rest
      | _ => rest
  | .fun declaration next _ | .jp declaration next =>
      (untargetedCallees headers declaration.value ++ untargetedCallees headers next).eraseDups
  | .cases cases =>
      (cases.alts.toList.flatMap fun alternative =>
        untargetedCallees headers alternative.getCode).eraseDups
  | .oset _ _ _ next _ | .uset _ _ _ next _ | .sset _ _ _ _ _ next _ | .setTag _ _ next _
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ | .del _ next _ => untargetedCallees headers next
  | .jmp .. | .return _ | .unreach _ => []

/-- The order of the functions that `f` (the definition `index` of `evaluation`) reaches by
calls, callees first and `f` last, or why the call graph has no such order: a call to an
identifier that is neither a definition of the C file nor a header function (`isHeader`; a
leaf of the order), with `describe` saying what it is, a call through another expression, a
builtin or recursion. -/
partial def callOrder (evaluation : Evaluation) (index : Nat)
    (describe : Clight.Ident → String) (isHeader : Clight.Ident → Bool) :
    Except String (List Nat) := do
  let identifiers := evaluation.definitions.map fun definition =>
    LP64ClightContext.sourceIdentifier definition.definition.name
  let rec visit (stack : List Nat) (done : List Nat) (i : Nat) : Except String (List Nat) := do
    if done.contains i then return done
    let some definition := evaluation.definitions[i]? | throw s!"no definition {i}"
    if stack.contains i then
      throw s!"the call graph of the C file is recursive at {definition.declaration.name}"
    let calls ← match statementCalls definition.lowered.function.body with
      | .ok calls => pure calls
      | .error reason => throw s!"the body of {definition.declaration.name} has {reason}"
    let mut done := done
    for identifier in calls do
      match identifiers.findIdx? (· == identifier) with
      | some j => done ← visit (i :: stack) done j
      | none =>
        unless isHeader identifier do
          throw s!"the body of {definition.declaration.name} has {describe identifier}"
    return done ++ [i]
  visit [] [] index

/-- The value of an expression in the derivation: the Clight value `value`, the Lean term it
encodes with its scalar, when known, the bits of an `int` constant and the word of a `long`
constant (or of an `int` constant cast to a `long` type). -/
structure Entry where
  value : Expr
  lean? : Option (LeanScalar × Expr) := none
  literal? : Option UInt32 := none
  long? : Option UInt64 := none

/-- An external function of the program that a body calls for its effect, at a fixed runtime
interface (`computesTheoremAt` at `runtime? := some runtime`): its identifier, the external
function, its signature and convention, the proof `member` that the program defines `identifier`
as that external function, and `call`, which gives, from the entries of the arguments of a call, the
result `v` of the call and the proof of `∀ memory, ∃ trace callMemory,
memory.PreservesExistingBlocks callMemory ∧ externalCall externalFunction vs memory trace v
callMemory` at the values `vs` of the arguments (the premise `hcall` of `CallsReturn.external`). -/
structure ExternalNode where
  identifier : Clight.Ident
  externalFunction : Clight.ExternalFunction
  argumentTypes : List Clight.CType
  resultType : Clight.CType
  convention : Clight.CallingConvention
  member : Expr
  call : List Entry → MetaM (Expr × Expr)

/-- The context of `callsReturn` for one function: the program, the runtime interface, the model,
the Clight function and its term, the returned value, the local `memory` of the premises, the
callees built before, by identifier, and the header functions of the lowered file. -/
structure Context where
  program : Expr
  runtime : Expr
  model : Expr
  function : Clight.Function
  functionE : Expr
  returned : Expr
  memory : Expr
  namesNodup : Expr
  callees : List (Clight.Ident × Node)
  headers : List HeaderNode
  /-- The scalar of the returned value. -/
  result : LeanScalar
  /-- The `Bool` conditions of the Lean function on the arguments (`leanConditions`), on which a
  branch whose truth value the arguments do not compute is split (`conditionSplit?`). -/
  conditions : List Expr := []
  /-- The proofs of the truth values of the conditions in the branch (`conditionSplit?`). -/
  hypotheses : List Expr := []
  /-- The body of the returned application, in a branch rewritten under the truth values of the
  splits around it, shared by the return equations of the branches below (`RewrittenCell`,
  `Context.assume`); `none` when the returned value is no scalar value of an application. -/
  rewritten : Option RewrittenCell := none
  /-- The external functions that a body calls for their effects (`ExternalNode`), at a fixed
  runtime interface. -/
  externals : List ExternalNode := []
  /-- Whether the `Computes` theorems of the callees quantify the runtime interface (`false` at a
  fixed runtime interface). -/
  boundRuntime : Bool := true
  /-- The hypotheses on the bound runtime interface that the `Computes` theorems of the callees
  take after it (`computesTheoremAt` with `runtimePremises`), in order. -/
  runtimeArgs : Array Expr := #[]
  /-- The rules of the truth values in `hypotheses` (`Truths.assume`, `Context.assume`; `none`
  before the first split), whose `excluded?` closes a branch that the truth values exclude
  (`Context.excluded?`). -/
  truths : Option Truths := none
  /-- The list `function.parameters ++ function.variables` as one term, whose tails the proofs of all
  assignments of the body share (`Context.localProof?`). -/
  locals : Thunk Expr := .mk fun _ => quote (function.parameters ++ function.variables)

/-- The jump of a function that calls itself in tail position back to the label at the start of
its body (`EmitC.Direct.Body.emitTailCall`: the assignments of the arguments to the parameters,
then `goto _start`), for `callsReturnFromWith`: the label `label`, and `jump`, which gives, from
the variables `variables` at the `goto` (the reader `var`), the temporaries term `tempsE` and the
truth values `hypotheses` of the branch of the `goto`, the Lean application `f b` of the call that
the jump makes and the derivation that the statement of the label, followed by the statements after
it, returns its value `scalarValue (encode (f b))` from `var` (the induction hypothesis of
`Runtime.Header.Inline.CallsReturn.loop`). -/
structure LoopJump where
  label : Clight.Ident
  jump : List (Clight.Ident × Clight.CType × Entry) → Expr → Expr → List Expr → MetaM (Expr × Expr)

/-- The value `v` of `some v`, the weak head normal form of `option`, when it does not depend on
the memory. -/
def someValue (context : Context) (option : Expr) (what : MessageData) : MetaM Expr := do
  let result ← whnf option
  unless result.isAppOfArity ``Option.some 2 do
    outsideDerivation m!"{what} is not computed from the arguments: {← ppExpr result}"
  let value ← instantiateMVars result.appArg!
  if value.containsFVar context.memory.fvarId! then
    outsideDerivation m!"{what} depends on the memory"
  return value

/-- `fun memory => Eq.refl (some value)`, the premise that an operation gives `some value` for
every memory. -/
def everyMemory (context : Context) (type value : Expr) : MetaM Expr := do
  let some_ := mkApp2 (mkConst ``Option.some [0]) type value
  mkLambdaFVars #[context.memory]
    (mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) type) some_)

/-- The type of the values of the model. -/
def Context.valueType (context : Context) : Expr :=
  mkApp (mkConst ``ClightSemantics.Model.Value) context.model

/-- The integer of a closed term of `Int` that the kernel reduces to `Int.ofNat` or `Int.negSucc`
of a numeral (`Kernel.whnf`), as `ClosureRoute.literalOf` reads a word. -/
def integerOf? (value : Expr) : MetaM (Option Int) := do
  let env ← getEnv
  let lctx ← getLCtx
  let natural (e : Expr) : Option Nat := match Kernel.whnf env lctx e with
    | .ok (.lit (.natVal n)) => some n
    | _ => none
  let .ok head := Kernel.whnf env lctx value | return none
  if head.isAppOfArity ``Int.ofNat 1 then return (natural head.appArg!).map Int.ofNat
  if head.isAppOfArity ``Int.negSucc 1 then return (natural head.appArg!).map Int.negSucc
  return none

/-- The switch argument of the discriminant `discriminant`, whose value at every memory is that of
`entry`: that value, the integer that `switchArgument` gives on it, and the premises
`hdiscriminant` and `hargument` of `CallsReturn.switch`. -/
def switchArgumentOf (context : Context) (entry : Entry) (discriminant : Clight.Expr) :
    MetaM (Expr × Int × Expr × Expr) := do
  let option := mkAppN (mkConst ``ClightSemantics.Model.switchArgument)
    #[context.model, entry.value, quote discriminant.typeOf]
  let some argument ← integerOf? (← someValue context option m!"the switch argument")
    | outsideDerivation m!"the switch argument is not an integer that the kernel computes"
  let hargument ← mkEqRefl (← mkAppOptM ``Option.some #[mkConst ``Int, toExpr argument])
  return (entry.value, argument, ← everyMemory context context.valueType entry.value, hargument)

/-- The number of the labeled statements `cases`. -/
def casesLength : Clight.LabeledStatements → Nat
  | .nil => 0
  | .cons _ _ tail => casesLength tail + 1

/-- `sequenceOfLabeledStatements cases` and its term, built from the subterms of the term `casesE`
of `cases`. -/
def sequenceOfCases : Clight.LabeledStatements → Expr → Clight.Statement × Expr
  | .nil, _ => (.skip, quote Clight.Statement.skip)
  | .cons _ statement tail, casesE =>
    let (rest, restE) := sequenceOfCases tail (casesE.getArg! 2)
    (.sequence statement rest,
      mkApp2 (mkConst ``Clight.Statement.sequence) (casesE.getArg! 1) restE)

/-- The statements that a switch on `argument` runs, `sequenceOfLabeledStatements (selectSwitch
argument cases)`, and their term from the subterms of the term `casesE` of `cases`: the selected
labeled statements are the suffix of `cases` of their length. -/
def selectedCases (argument : Int) (cases : Clight.LabeledStatements) (casesE : Expr) :
    Clight.Statement × Expr :=
  let selected := ClightSemantics.selectSwitch argument cases
  let selectedE := (casesLength cases - casesLength selected).fold
    (fun _ _ term => term.getArg! 2) casesE
  sequenceOfCases selected selectedE

/-- The literal `bits` is a value of the unsigned integer type `type`. -/
def literalFits (type : Clight.CType) (bits : UInt32) : Bool :=
  match type with
  | .int .i8 .unsigned _ => bits < 256
  | .int .i16 .unsigned _ => bits < 65536
  | .int .i32 .unsigned _ => true
  | .int .ibool .unsigned _ => bits < 2
  | _ => false

/-- The word of a constant entry `entry` of type `source` after its cast to the `long` type
`target`: the word of a `long` constant, the zero extension of an unsigned `int` constant and the
sign extension of a signed one. -/
def literalLong? (source target : Clight.CType) (entry : Entry) : Option UInt64 :=
  match target with
  | .long _ _ =>
    match entry.long?, source, entry.literal? with
    | some word, _, _ => some word
    | none, .int .i32 .signed _, some bits =>
      some (if bits < 0x80000000 then bits.toUInt64 else bits.toUInt64 ||| 0xFFFFFFFF00000000)
    | none, .int _ .unsigned _, some bits => some bits.toUInt64
    | _, _, _ => none
  | _ => none

/-- The bits of the cast of a `long` constant with the word `word` to the `int` type `target`: the
low 32 bits for an `int`, the low 16 or 8 bits for an unsigned `short` or `char`, and `0` or `1`
for a `_Bool`. -/
def literalInt? (target : Clight.CType) (word : UInt64) : Option UInt32 :=
  match target with
  | .int .i32 _ _ => some word.toUInt32
  | .int .i16 .unsigned _ => some (word.toUInt32 &&& 0xFFFF)
  | .int .i8 .unsigned _ => some (word.toUInt32 &&& 0xFF)
  | .int .ibool _ _ => some (if word == 0 then 0 else 1)
  | _ => none

/-- The proof that the Clight type `type` is a by-value type (`ClightSemantics.ByValueType`):
`int`, `long`, `float` or a pointer (the type of an erased parameter); `none` for another type. -/
def byValueTypeProof? : Clight.CType → Option Expr
  | .int size signedness attributes =>
    some (mkApp3 (mkConst ``ClightSemantics.ByValueType.int) (quote size) (quote signedness)
      (quote attributes))
  | .long signedness attributes =>
    some (mkApp2 (mkConst ``ClightSemantics.ByValueType.long) (quote signedness)
      (quote attributes))
  | .float size attributes =>
    some (mkApp2 (mkConst ``ClightSemantics.ByValueType.float) (quote size) (quote attributes))
  | .pointer pointee attributes =>
    some (mkApp2 (mkConst ``ClightSemantics.ByValueType.pointer) (quote pointee)
      (quote attributes))
  | _ => none

/-- The entry of the cast `value` of the entry `entry` from `source` to `target`, with the word
of `literalLong?` when the kernel checks that `value` is `Value.long` of it, and the bits of
`literalInt?` of the word of a `long` constant when the kernel checks that `value` is
`Value.int` of them. -/
def castEntry (entry : Entry) (source target : Clight.CType) (value : Expr) : MetaM Entry := do
  let kernelIs (expected : Expr) : MetaM Bool :=
    kernelEqual (.mkSimple "constant of a cast") value expected
  let mut long? := none
  if let some word := literalLong? source target entry then
    if ← kernelIs (mkApp (mkConst ``Concrete.Value.long) (toExpr word)) then long? := some word
  let mut literal? := entry.literal?.filter (literalFits target)
  if literal?.isNone then
    if let some bits := entry.long?.bind (literalInt? target) then
      if ← kernelIs (mkApp (mkConst ``Concrete.Value.int) (toExpr bits)) then literal? := some bits
  return { value, literal?, long? }

/-- The value of the expression `e` in the derivation, as `evalExpr?` computes it from the
variables `variables` and the temporaries `temps`. -/
partial def evalEntry (context : Context) (variables : List (Clight.Ident × Clight.CType × Entry))
    (temps : List (Clight.Ident × Entry)) (e : Clight.Expr) : MetaM Entry := do
  let typeOf (e : Clight.Expr) := quote e.typeOf
  match e with
  | .constInt bits _ =>
    return { value := mkApp (mkConst ``Concrete.Value.int) (toExpr bits), literal? := some bits }
  | .constLong bits _ =>
    return { value := mkApp (mkConst ``Concrete.Value.long) (toExpr bits), long? := some bits }
  | .variable x type =>
    let some (_, type', entry) := variables.find? (·.1 == x)
      | throwError "the variable {repr x} is read before it is set"
    -- A local variable (not a parameter) of a pointer type is set by `CallsReturn.assignDeclared`,
    -- whose reader `setDeclaredVariable` compares by `Program.declarationTypeBEq`.
    -- So is a parameter of a small `Int` (`LeanScalar.smallInt`), of an object type, whose node
    -- reads its parameters by `declaredParameterValue?`.
    unless scalarTypeBEq type' type || ((context.function.variables.any (·.1 == x) ||
        entry.lean?.any (·.1.isTagged)) && Program.declarationTypeBEq type' type) do
      throwError "the variable {repr x} is read at another type"
    return entry
  | .tempVariable x _ =>
    let some (_, entry) := temps.find? (·.1 == x)
      | throwError "the temporary {repr x} is read before it is set"
    return entry
  | .unary operation value _ =>
    let v ← evalEntry context variables temps value
    let option := mkAppN (mkConst ``ClightSemantics.Model.unary)
      #[context.model, toExpr operation, v.value, typeOf value, context.memory]
    return { value := ← someValue context option m!"a unary operation" }
  | .binary operation left right _ =>
    let a ← evalEntry context variables temps left
    let b ← evalEntry context variables temps right
    let option := mkAppN (mkConst ``ClightSemantics.Model.binary)
      #[context.model, toExpr operation, a.value, typeOf left, b.value, typeOf right,
        context.memory]
    return { value := ← someValue context option m!"a binary operation" }
  | .cast value type =>
    let v ← evalEntry context variables temps value
    if scalarTypeBEq value.typeOf type && v.lean?.any fun (scalar, _) =>
        match scalar with | .row .uint32 | .row .uint64 | .row .usize => true | _ => false then
      return v
    -- A literal that fits the unsigned target type is its own cast.
    if let some bits := v.literal?.filter (literalFits type) then
      return { value := v.value, literal? := some bits }
    let option := mkAppN (mkConst ``ClightSemantics.Model.cast)
      #[context.model, v.value, typeOf value, quote type, context.memory]
    castEntry v value.typeOf type (← someValue context option m!"a cast")
  | _ => outsideDerivation m!"the expression is not a constant, a variable, a temporary, an operation or \
      a cast"

/-- The word of a literal entry as a `long`: its `long` word, or the bits of an `int` constant
below `2 ^ 31`, which the zero and the sign extension keep. -/
def Entry.word? (entry : Entry) : Option UInt64 :=
  entry.long? <|> (entry.literal?.filter (· < 0x80000000)).map (·.toUInt64)

/-- The Lean `Nat` `n` of a Clight value `value` that is, syntactically, the tagged scalar
`Value.long (taggedWord n)` of `n` (`lean_box(n)`), the result of a header row whose function
returns a `Nat`, such as `Closing.Input.unsignedToNat_computes`, or `scalarValue (.uint64
(taggedWord n))`, the same value by definition, the result of a callee that returns a `Nat`
(`LeanScalar.taggedNatResult`). -/
def taggedNat? (value : Expr) : Option Expr :=
  let word? := if value.isAppOfArity ``Concrete.Value.long 1 then some value.appArg!
    else if value.isAppOfArity ``scalarValue 1 &&
        value.appArg!.isAppOfArity ``CertiLean.Runtime.Scalar.uint64 1 then
      some value.appArg!.appArg!
    else none
  match word? with
  | some word => if word.isAppOfArity ``Concrete.Runtime.taggedWord 1 then some word.appArg!
    else none
  | none => none

/-- The Lean `Int` `i` of a Clight value `value` that is, syntactically, the scalar object
`Value.long (taggedWord (Source.Model.intPayload i))` of `i`, the result of a header row whose
function returns an `Int`, such as `Tactic.Header.IntArith.computes_intBinary_small`, or else
`Int.ofNat n` when `value` is the tagged scalar of a Lean `Nat` `n` (`taggedNat?`), such as the
result of `Tactic.Header.NatToInt.computes_natToInt_small`. -/
def taggedInt? (value : Expr) : Option Expr := do
  let n ← taggedNat? value
  if n.isAppOfArity ``Source.Model.intPayload 1 then some n.appArg!
  else some (mkApp (mkConst ``Int.ofNat) n)

/-- A proof of `goal` by `decide` for each constructor of the `Bool` and enumeration variables in it: of
`x.ctorIdx < 2 ^ 63`, the bound of a number that an enumeration `x` determines. -/
def decideByCases (goal : Expr) : MetaM Expr := do
  let goal ← instantiateMVars goal
  let splits ← (collectFVars {} goal).fvarIds.toList.filterMapM fun x => do
    let some scalar ← LeanScalar.ofType? (← x.getType) | return none
    return scalar.cases?.map fun (casesOn, constructors) => (mkFVar x, casesOn, constructors)
  casesProve mkDecideProof goal splits

/-- The Lean argument of a callee parameter of scalar `scalar` from the entry of its argument; for
a `UInt32` parameter and a `Char` argument, its code point `Char.val` (the encoding of a `Char`,
`LeanScalar.encode`); for a `USize` parameter and a literal word below `2 ^ 32`, the `USize`
numeral of the word; for a structure with a scalar field (`LeanScalar.wrap`), its constructor on
the argument of the field when there are no proof fields; for a small `Int` (`LeanScalar.smallInt`) and the scalar object of a
known `Int` `i` (`taggedInt?`), `⟨i, h⟩` with the proof `h : Source.Model.IntSmall i` by
`decide`. -/
partial def argumentOf (scalar : LeanScalar) (entry : Entry) : MetaM Expr := do
  if let some (scalar', lean) := entry.lean? then
    let same : Bool := match scalar, scalar' with
      | .row kind, .row kind' => ScalarRow.ofKind kind == ScalarRow.ofKind kind'
      | .bool, .bool | .char, .char => true
      | .enum type _, .enum type' _ => type == type'
      | .decision p, .decision q => p == q
      | .wrap type .., .wrap type' .. => type == type'
      | _, _ => false
    if same then return lean
    -- Follow the very projection used by LeanScalar.encode. Proof fields
    -- remain on the original value. Tagged objects have a separate ABI.
    if let (.row _, .wrap _ _ project inner) := (scalar, scalar') then
      unless scalar'.isTagged do
        return ← argumentOf scalar { entry with lean? := some (inner, mkApp project lean) }
    -- A `Char` argument of a `UInt32` parameter (a header row or a callee): its code point.
    if let (.row .uint32, .char) := (scalar, scalar') then return mkApp (mkConst ``Char.val) lean
    -- An enum's C argument is its byte encoding; the call still checks the actual C cast.
    if let (.row .uint8, .enum type _) := (scalar, scalar') then return enumByte type lean
  if scalar.isSmallInt then
    let some i := taggedInt? entry.value
      | outsideDerivation m!"the argument of an Int parameter is not the scalar object of a known Int"
    let bound := mkApp (mkConst ``Source.Model.IntSmall) i
    return mkApp4 (mkConst ``Subtype.mk [1]) (mkConst ``Int) (mkConst ``Source.Model.IntSmall) i
      (← mkDecideProof bound)
  if scalar.isSmallNat then
    let some n := taggedNat? entry.value
      | outsideDerivation m!"the argument of a Nat parameter is not the tagged scalar of a known Nat"
    return mkApp4 (mkConst ``Subtype.mk [1]) (mkConst ``Nat) LeanScalar.smallNatPredicate n
      (← decideByCases (LeanScalar.smallNatBoundOf n))
  if let .wrap _ constructor _ inner := scalar then
    -- A bare C word carries no witness for a predicate on the field. A known
    -- Lean value of the same type was already returned above.
    if (← getConstInfoCtor constructor.getAppFn.constName!).numFields > 1 then
      outsideDerivation m!"a structure with proof fields needs its original Lean argument"
    return mkApp constructor (← argumentOf inner entry)
  if let (.row .uint64, some word) := (scalar, entry.long?) then return toExpr word
  if let (.row .usize, some word) := (scalar, entry.word?) then
    -- `USize.toUInt64_ofNat` gives the `long` word of the literal on both platform widths.
    if word.toNat < 4294967296 then return ← mkNumeral (mkConst ``USize) word.toNat
    outsideDerivation m!"the USize literal {word} is not below 2 ^ 32: its USize value is the literal \
      modulo 2 ^ System.Platform.numBits, which is opaque"
  match scalar, entry.literal? with
  | .row .uint32, some bits => return toExpr bits
  | .row .uint8, some bits =>
    if bits < 256 then return toExpr bits.toUInt8
    outsideDerivation m!"the argument {bits} is not a byte"
  | .row .uint16, some bits =>
    if bits < 65536 then return toExpr bits.toUInt16
    outsideDerivation m!"the argument {bits} is not a 16-bit value"
  | .bool, some bits =>
    if bits == 0 then return mkConst ``Bool.false
    if bits == 1 then return mkConst ``Bool.true
    outsideDerivation m!"the argument {bits} is not the byte of a Bool"
  | .enum _ constructors, some bits =>
    let some constructor := constructors[bits.toNat]?
      | outsideDerivation m!"the argument {bits} is not the byte of a constructor"
    return mkConst constructor
  | .char, some bits =>
    let c := Char.ofNat bits.toNat
    if c.val == bits then return toExpr c
    outsideDerivation m!"the argument {bits} is not the code point of a Char"
  | _, _ => outsideDerivation m!"the argument is not the Clight value of a known Lean term of the \
      parameter type"

/-- The proof that the Clight value of a Lean term `x` of the scalar `scalar` is a casted value
of its Clight type: `UIntWidth.castedValue` at the unsigned width of `scalar` and the Lean word
of `x` (for a small `Int`, the word `taggedWord (intPayload x.val)` of its scalar object at
`UInt64`, the width of `LeanScalar.impureRow`). -/
def castedLemma (program runtime : Expr) (scalar : LeanScalar) (x : Expr) : Expr :=
  let castedAt (width : Name) (argument : Expr) : Expr :=
    mkApp4 (mkConst ``UIntWidth.castedValue) program runtime (mkConst width) argument
  match scalar with
  | .row .uint8 => castedAt ``UIntWidth.uint8 x
  | .row .uint16 => castedAt ``UIntWidth.uint16 x
  | .row .uint32 => castedAt ``UIntWidth.uint32 x
  | .row .uint64 => castedAt ``UIntWidth.uint64 x
  | .row .usize => castedAt ``UIntWidth.uint64 (mkApp (mkConst ``USize.toUInt64) x)
  | .decision p => castedAt ``UIntWidth.uint8
      (mkApp (mkConst ``Bool.toUInt8) (mkApp2 (mkConst ``Decidable.decide) p x))
  | .bool => castedAt ``UIntWidth.uint8 (mkApp (mkConst ``Bool.toUInt8) x)
  | .char => castedAt ``UIntWidth.uint32 (mkApp (mkConst ``Char.val) x)
  | .enum type _ => castedAt ``UIntWidth.uint8 (enumByte type x)
  | .wrap _ _ projection inner => castedLemma program runtime inner (mkApp projection x)

/-- The cast of the value of `entry` from `source` to `target` and the premise
`∀ memory, model.cast value source target memory = some cast`: the value itself, by
`castedLemma`, when the types are the same scalar type and the value is the Clight value of a
Lean term (the kernel does not compute the cast of a term that is not a literal); otherwise the
cast the model computes, by `Eq.refl`. -/
def castProof (context : Context) (entry : Entry) (source target : Clight.CType) :
    MetaM (Entry × Expr) := do
  if scalarTypeBEq source target then
    if let some (scalar, lean) := entry.lean? then
      return (entry, castedLemma context.program context.runtime scalar lean)
  let option := mkAppN (mkConst ``ClightSemantics.Model.cast)
    #[context.model, entry.value, quote source, quote target, context.memory]
  let value ← someValue context option m!"a cast"
  return (← castEntry entry source target value, ← everyMemory context context.valueType value)

/-- The values of the arguments `args` of a call, cast to the parameter types `types`, and the
premise `∀ memory, evalArgs? model var temps memory args types = some values`
(`evalArgs?_cons_of`). -/
def argumentsProof (context : Context) (var tempsE : Expr) :
    List (Clight.Expr × Entry) → List Clight.CType → MetaM (Expr × Expr)
  | [], [] => do
    let valueType := context.valueType
    let nil := mkApp (mkConst ``List.nil [0]) valueType
    return (nil, ← everyMemory context (mkApp (mkConst ``List [0]) valueType) nil)
  | (e, entry) :: args, t :: types => do
    let hvalue ← everyMemory context context.valueType entry.value
    let (cast, hcast) ← castProof context entry e.typeOf t
    let (values, hrest) ← argumentsProof context var tempsE args types
    let proof := mkAppN (mkConst ``evalArgs?_cons_of)
      #[context.model, var, tempsE, quote e, quote (args.map (·.1)), quote t, quote types,
        entry.value, cast.value, values, hvalue, hcast, hrest]
    return (mkApp3 (mkConst ``List.cons [0]) context.valueType cast.value values, proof)
  | _, _ => throwError "the call has a number of arguments other than its parameters"

/-- The elements of a list literal. -/
partial def listElements (e : Expr) : List Expr :=
  if e.isAppOfArity ``List.cons 3 then e.appFn!.appArg! :: listElements e.appArg! else []

/-- The elements of the list `e`, by `whnf` of `e` and of each tail. -/
partial def listElementsWhnf (e : Expr) : MetaM (List Expr) := do
  let e ← whnf e
  if e.isAppOfArity ``List.cons 3 then return e.appFn!.appArg! :: (← listElementsWhnf e.appArg!)
  if e.isAppOfArity ``List.nil 1 then return []
  throwError "the arguments of the callee theorem are not a list: {← ppExpr e}"

/-- A proof of `value = expected` for a Clight value `value` whose entry has the word `word?`
(`Entry.word?`) and the Clight value `expected` of a Lean term (the value of the parameter in the
`Computes` theorem of the callee, or a returned literal, `literalLean?`): `Eq.refl` when the kernel
checks it; for a word `n` below `2 ^ 32` and the value of a `USize` literal (`argumentOf`), whose
word the kernel does not compute (`System.Platform.numBits` is opaque), the symmetric congruence
of `USize.toUInt64_ofNat`, which holds on both platform widths, when the kernel checks that its two
sides are `value` and `expected`. -/
def argumentEquation (value expected : Expr) (word? : Option UInt64) : MetaM Expr := do
  let kernelDefEq (a b : Expr) : MetaM Bool := do
    ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) a b)
  if ← kernelDefEq value expected then return ← mkEqRefl value
  let failure := m!"the argument {value} is not the value {expected} of the parameter in the \
    callee theorem"
  let some word := word? | outsideDerivation failure
  unless word.toNat < 4294967296 do outsideDerivation failure
  let n := mkRawNatLit word.toNat
  let .forallE _ bound _ _ ←
      Meta.instantiateForall (← inferType (mkConst ``USize.toUInt64_ofNat)) #[n]
    | throwError failure
  let equation := mkApp2 (mkConst ``USize.toUInt64_ofNat) n (← mkDecideProof bound)
  let proof ← mkEqSymm (← mkCongrArg (mkConst ``scalarValue)
    (← mkCongrArg (mkConst ``CertiLean.Runtime.Scalar.usize) equation))
  let some (_, left, right) := (← inferType proof).eq? | throwError failure
  unless (← kernelDefEq value left) && (← kernelDefEq right expected) do outsideDerivation failure
  return proof

/-- A proof of `[a, ...] = [b, ...]` in `List type` from the proofs `equations` of `a = b`, ...,
by `congr` of `List.cons`. -/
def listEquation (type : Expr) : List Expr → MetaM Expr
  | [] => mkEqRefl (mkApp (mkConst ``List.nil [0]) type)
  | equation :: rest => do
    mkCongr (← mkCongrArg (mkApp (mkConst ``List.cons [0]) type) equation)
      (← listEquation type rest)

/-- The premise `hargs : ∀ memory, evalArgs? ... = some values` of a call transported to
`some vs`, the values `vs` of the parameters in the `Computes` theorem of the callee, by
`argumentEquation` of each argument and its word in `words`, when the kernel does not check
`values = vs`. -/
def argumentsTo (context : Context) (values vs hargs : Expr) (words : List (Option UInt64)) :
    MetaM Expr := do
  if ← kernelEqual (.mkSimple "arguments of a call") values vs then return hargs
  let expected ← listElementsWhnf vs
  let elements := listElements values
  unless expected.length == elements.length && words.length == elements.length do
    throwError "the call has a number of arguments other than its callee theorem"
  let equations ← ((elements.zip expected).zip words).mapM fun ((value, e), word?) =>
    argumentEquation value e word?
  let valuesEq ← listEquation context.valueType equations
  let some_ := mkApp (mkConst ``Option.some [0]) (mkApp (mkConst ``List [0]) context.valueType)
  forallTelescope (← inferType hargs) fun memory _ => do
    mkLambdaFVars memory (← mkEqTrans (mkAppN hargs memory) (← mkCongrArg some_ valuesEq))

/-- The proof of `(x, type) ∈ function.parameters ++ function.variables` for the function of `context`,
the premise `hlocal` of an assignment to its local variable `x` of the type `type`; `none` when it has
no such variable. -/
def Context.localProof? (context : Context) (x : Clight.Ident) (type : Clight.CType) :
    MetaM (Option Expr) := do
  let locals := context.function.parameters ++ context.function.variables
  let some position := locals.findIdx? fun (y, t) =>
      y == x && CertiLean.CompCert.V318.Concrete.Runtime.clightTypeBEq t type
    | return none
  Module.memOf context.locals.get position

/-- The Lean term and scalar of the result of the function `function` of a header row on the Lean
values `parts` (`decide` of it when it is a `Decidable` instance), when `value`, the value of
the row, is the Clight value of its scalar. -/
def rowResult? (function : Name) (parts : Array Expr) (value : Expr) :
    MetaM (Option (LeanScalar × Expr)) := do
  try
    let application := mkAppN (mkConst function) parts
    let resultType ← whnfR (← inferType application)
    let (scalar?, lean) ← if resultType.isAppOfArity ``Decidable 1 then
        pure (some LeanScalar.bool,
          mkApp2 (mkConst ``Decidable.decide) resultType.appArg! application)
      else pure (← LeanScalar.ofType? resultType, application)
    let some scalar := scalar? | return none
    if (← isDefEq value (mkApp (mkConst ``scalarValue) (scalar.encode lean))) then
      return some (scalar, lean)
    return none
  catch error =>
    stepFails (function.str "result of the row") error
    return none

/-- The proof of `Concrete.Value.int (if b then 1 else 0) = scalarValue (.uint8 b.toUInt8)` at the
`Bool` term `b`: the Clight value of a decision `b`, the value of the comparison rows
(`Tactic.Header.NatCompare`), is the Clight value of the `Bool` `b`, `scalarValue` of its
`LeanScalar.bool` encoding, by `Bool.rec` with `Eq.refl` at `false` and at `true`. -/
def boolValueEquation (b : Expr) : MetaM Expr := do
  let bool := mkConst ``Bool
  let word := mkConst ``UInt32
  let one ← mkNumeral word 1
  let zero ← mkNumeral word 0
  let side (x : Expr) : Expr × Expr :=
    let condition := mkApp3 (mkConst ``Eq [1]) bool x (mkConst ``Bool.true)
    let decision := mkApp2 (mkConst ``instDecidableEqBool) x (mkConst ``Bool.true)
    (mkApp (mkConst ``Concrete.Value.int)
        (mkApp5 (mkConst ``ite [1]) word condition decision one zero),
      mkApp (mkConst ``scalarValue)
        (mkApp (mkConst ``CertiLean.Runtime.Scalar.uint8) (mkApp (mkConst ``Bool.toUInt8) x)))
  let motive ← withLocalDeclD `b bool fun x => do
    let (lhs, rhs) := side x
    mkLambdaFVars #[x] (← mkEq lhs rhs)
  let (atFalse, _) := side (mkConst ``Bool.false)
  let (atTrue, _) := side (mkConst ``Bool.true)
  return mkApp4 (mkConst ``Bool.rec [.zero]) motive (← mkEqRefl atFalse) (← mkEqRefl atTrue) b

/-- The Lean term `decide p` of the result of the function `function` of a header row on the Lean
values `parts`, a `Decidable p` instance, with the proof `value = scalarValue (.uint8
(decide p).toUInt8)` (`boolValueEquation`), when `value`, the value of the row, is
`.int (if b then 1 else 0)` of a `b` that is definitionally `decide p` (by `isDefEq` within `20000`
thousand heartbeats, counted on its own, `tryFresh`): a comparison on symbolic values, whose `if`
neither `isDefEq` nor the kernel reduces to the `Bool` encoding (`rowResult?`). -/
def boolRowResult? (function : Name) (parts : Array Expr) (value : Expr) :
    MetaM (Option (Expr × Expr)) := do
  unless value.isAppOfArity ``Concrete.Value.int 1 && value.appArg!.isAppOfArity ``ite 5 do
    return none
  tryFresh (withTheReader Core.Context (capHeartbeats 20000000) do
    let application := mkAppN (mkConst function) parts
    let resultType ← whnfR (← inferType application)
    unless resultType.isAppOfArity ``Decidable 1 do return none
    let lean := mkApp2 (mkConst ``Decidable.decide) resultType.appArg! application
    let equation ← boolValueEquation lean
    let some (_, lhs, _) := (← inferType equation).headBeta.eq? | return none
    unless ← withNewMCtxDepth (isDefEq value lhs) do return none
    return some (lean, equation))
    fun error => do
      stepFails (function.str "result of the row") error
      return none

/-- The theorem of the header row of `header` applied to the program and the runtime interface of
`context`, at a parameter of type `Closing.Input` the input that the member of `header` is about
(the last argument of `Closing.Input.unsignedToNat_mem input`, an instruction node), the
identifiers `identifiers` of the C names of the body of `header` at its parameters of type
`Clight.Ident`, in order, proofs by `decide` of its propositions (the identifiers are distinct, or
a bound on a `Nat` argument, for each constructor of an enumeration in it, `decideByCases`; the
bound `IntSmall x.val` of a small `Int` `x` by its
`Subtype.property`, `LeanScalar.smallIntBound?`) and the Lean values of its other parameters,
which are the Lean terms of `entries` (`argumentOf`; at a parameter of type `Nat`, the `Nat` whose
tagged scalar is the value of the entry, `taggedNat?`, at a parameter of type `Int`, the value
`x.val` of the Lean term `x` of a small `Int` (`LeanScalar.smallInt`) of the entry or else the
`Int` whose scalar object it is, `taggedInt?`, and at another parameter the value at the
`LeanScalar` of its type or, when that is none, of the weak head normal form of its type, such as
`Int8` for `IntArithClight.Signed.Carrier .int8`), with the Lean values; a parameter named in
`header.premises` takes the argument its builder gives. It fails on the premise
`System.Platform.numBits = 64` of a row of 64-bit targets only (`Tactic.Header.isPlatformPremise`),
which the kernel does not decide. -/
partial def headerApplication (context : Context) (header : HeaderNode) (proof type : Expr)
    (identifiers : List Clight.Ident) (entries : List Entry) (parts : Array Expr) :
    MetaM (Expr × Expr × Array Expr) := do
  let .forallE name domain body _ := type
    | unless entries.isEmpty do
        throwError "the call of {header.row.symbol} has more arguments than {header.row.computes}"
      return (proof, type, parts)
  let next (value : Expr) (identifiers : List Clight.Ident) (entries : List Entry)
      (parts : Array Expr) :=
    headerApplication context header (mkApp proof value) (body.instantiate1 value) identifiers
      entries parts
  if let some premise := header.premises.lookup name then
    next (← premise domain) identifiers entries parts
  else if name == `program then next context.program identifiers entries parts
  else if name == `runtime then next context.runtime identifiers entries parts
  else if domain.isConstOf ``Closing.Input then
    let some input := header.member.getAppArgs.back?
      | throwError "{header.row.computes} is about an input, and the member of the node of \
          {header.row.symbol} is about none"
    unless ← isDefEq (← inferType input) domain do
      throwError "{header.row.computes} is about an input, and the member of the node of \
        {header.row.symbol} is not about one"
    next input identifiers entries parts
  else if domain.isConstOf ``Clight.Ident then
    let identifier :: rest := identifiers
      | throwError "{header.row.computes} takes more identifiers than the C names of \
          {header.row.symbol}"
    next (quote identifier) rest entries parts
  else if CertiLean.Tactic.Header.isPlatformPremise domain then
    outsideDerivation m!"{header.row.computes} assumes System.Platform.numBits = 64 (a row of 64-bit \
      targets only), which the kernel does not decide"
  else if (← isProp domain) then
    if let some bound ← LeanScalar.additiveBound? domain parts then
      next bound identifiers entries parts
    else if let some bound := LeanScalar.smallIntBound? domain then
      next bound identifiers entries parts
    else if let some bound ← LeanScalar.smallNatBound? domain then
      next bound identifiers entries parts
    else next (← decideByCases domain) identifiers entries parts
  else if domain.isConstOf ``Nat then
    let entry :: rest := entries
      | throwError "the call of {header.row.symbol} has fewer arguments than \
          {header.row.computes}"
    let some n := taggedNat? entry.value
      | outsideDerivation m!"the argument of the Nat parameter {name} of {header.row.computes} is not the \
          tagged scalar of a known Nat"
    next n identifiers rest (parts.push n)
  else if domain.isConstOf ``Int then
    let entry :: rest := entries
      | throwError "the call of {header.row.symbol} has fewer arguments than \
          {header.row.computes}"
    let some i := (match entry.lean? with
        | some (scalar, x) =>
          if scalar.isSmallInt then some (LeanScalar.smallIntValue x)
          else if scalar.isAdditive then some (LeanScalar.additiveValue x) else none
        | none => none) <|> taggedInt? entry.value
      | outsideDerivation m!"the argument of the Int parameter {name} of {header.row.computes} is not the \
          scalar object of a known Int"
    next i identifiers rest (parts.push i)
  else
    let scalar? ← match ← LeanScalar.ofType? domain with
      | some scalar => pure (some scalar)
      | none => LeanScalar.ofType? (← whnf domain)
    let some scalar := scalar?
      | outsideDerivation m!"the parameter {name} of {header.row.computes} has the type \
          {← ppExpr domain}, which is not Bool, an unsigned integer type or an enumeration"
    let entry :: rest := entries
      | throwError "the call of {header.row.symbol} has fewer arguments than \
          {header.row.computes}"
    let part ← argumentOf scalar entry
    next part identifiers rest (parts.push part)

/-- The proof of `Computes program runtime header.function vs v` for a call of the header
function `header` whose arguments have the entries `entries`, by the theorem of its header row
(`headerApplication`), and the Lean term of its result `v` (`rowResult?`); for a decision whose
value is `.int (if b then 1 else 0)` of symbolic values (`boolRowResult?`), the theorem rewritten to
`v = scalarValue (.uint8 (decide p).toUInt8)` and the `Bool` `decide p`. -/
def headerComputes (context : Context) (header : HeaderNode) (entries : List Entry) :
    MetaM (Expr × Option (LeanScalar × Expr)) := do
  let info ← getConstInfo header.row.computes
  unless info.levelParams.isEmpty do
    throwError "the header row {header.row.computes} is universe polymorphic"
  let (proof, type, parts) ←
    headerApplication context header (mkConst header.row.computes) info.type header.identifiers
      entries #[]
  unless type.isAppOfArity ``Computes 5 do
    throwError "the statement of {header.row.computes} is not a `Computes` statement"
  if let some result ← rowResult? header.row.function parts (type.getArg! 4) then
    return (proof, some result)
  -- A decision on symbolic values: the `Computes` theorem at the Clight value of the `Bool`.
  if let some (lean, equation) ← boolRowResult? header.row.function parts (type.getArg! 4) then
    let motive := mkAppN type.getAppFn (type.getAppArgs.extract 0 4)
    return (← mkEqMP (← mkCongrArg motive equation) proof, some (.bool, lean))
  return (proof, none)

/-- The Lean value of a parameter in the term `encode x` of its scalar (`LeanScalar.encode`). -/
def decodeArgument (scalar : LeanScalar) (e : Expr) : Expr :=
  match scalar with
  | .row .usize | .bool | .char => e.appArg!.appArg!
  | .row _ => e.appArg!
  | .decision _ | .enum .. => e.appArg!.appArg!.appArg!
  | .wrap _ _ _ inner => (decodeArgument inner e).appArg!

/-- Unwrapped, platform-independent unsigned scalar rows. -/
def fixedWidthWord : LeanScalar → Bool
  | .row .uint8 | .row .uint16 | .row .uint32 | .row .uint64 => true
  | _ => false

/-- For a fixed-width word or in a branch of a split (`conditionSplit?`), the Lean term of the returned literal
`cast` of the scalar of the returned value: `false` or `true` for `0` or `1` of a `Bool`, the
numeral of an unsigned integer; with the proof that `cast.value` is `scalarValue` of its encoding
(`argumentEquation`: `Eq.refl`, or `USize.toUInt64_ofNat` for a `USize` numeral below
`2 ^ 32`). -/
def literalLean? (context : Context) (cast : Entry) :
    MetaM (Option (LeanScalar × Expr × Expr)) := do
  if context.hypotheses.isEmpty && !fixedWidthWord context.result then return none
  let some word := cast.long? <|> cast.literal?.map (·.toUInt64) | return none
  let lean? ← match context.result with
    | .bool => pure <| if word == 0 then some (mkConst ``Bool.false)
        else if word == 1 then some (mkConst ``Bool.true) else none
    | .row _ => pure (some (← mkNumeral context.result.leanType word.toNat))
    | _ => pure none
  let some lean := lean? | return none
  let encoded := mkApp (mkConst ``scalarValue) (context.result.encode lean)
  try return some (context.result, lean, ← argumentEquation cast.value encoded (some word))
  catch error =>
    stepFails (.mkSimple "returned literal") error
    return none

/-- `context` in a branch with the truth values `hypotheses` of its condition (`truthsOf`) as
well, with their rules (`Truths.assume` after those of `context`, its heartbeats counted from its
own start, `tryFresh`; the rules of `context` when it fails), and with the cell of the returned
application under these rules (`RewrittenCell.branch`), below the cell of `context`: the return
equations of the branches share the body of the function (`branchEquation`). -/
def Context.assume (context : Context) (hypotheses : List Expr) : MetaM Context := do
  let truths ← tryFresh (do
      let truths ← match context.truths with
        | some truths => pure truths
        | none => Truths.start
      some <$> truths.assume hypotheses)
    fun error => do
      stepFails (.mkSimple "truth values of a branch") error
      return context.truths
  let rewritten ← context.rewritten.mapM (·.branch truths)
  return { context with hypotheses := hypotheses ++ context.hypotheses, rewritten, truths }

/-- The proof of `False` of a branch whose truth values exclude it (`Truths.excluded?` of
`context.truths`): no execution reaches it. -/
def Context.excluded? (context : Context) : Option Expr :=
  context.truths.bind (·.excluded?)

/-- `x.ctorIdx.toUInt8.toNat = x.ctorIdx` for a variable `x` of an enumeration (one of the splits of
`casesProve`): the number that the C file reads from the byte of `x` is the one that the source compares. -/
def byteFact? : Expr × Name × List Expr → MetaM (Option Expr)
  | split@(x, _, _) => do
    let .const type [] ← inferType x | return none
    let index := type.str "ctorIdx"
    unless type != ``Bool && (← getEnv).contains index do return none
    let goal ← mkEq (mkApp (mkConst ``UInt8.toNat) (enumByte type x)) (mkApp (mkConst index) x)
    return some (← casesRefl goal [split])

/-- If the compiler compares payloads, prove that the projection reflects
equality of the original arguments. Both operands must use the same view. -/
private def payloadDecision? (lean application : Expr) : MetaM (Option Expr) := do
  let (left, right) := (lean.headBeta, application.headBeta)
  unless left.isAppOfArity ``Decidable.decide 2 && right.isAppOfArity ``Decidable.decide 2 do
    return none
  let (p, q) := (left.getArg! 0, right.getArg! 0)
  let some (type, x, y) := q.eq? | return none
  let some (_, a, b) := p.eq? | return none
  withLocalDeclD `z type fun z => do
    for field in (← Retain.payloads z).extract 1 do
      let view ← mkLambdaFVars #[z] field
      unless ← isDefEq a (mkApp view x) do continue
      unless ← isDefEq b (mkApp view y) do continue
      let inj ← Lean.Elab.Term.TermElabM.run' (Retain.payloadInjection z field)
      let forward ← withLocalDeclD `h p fun h => mkLambdaFVars #[h] (mkApp3 inj x y h)
      let backward ← withLocalDeclD `h q fun h => do
        mkLambdaFVars #[h] (← mkCongrArg view h)
      let same := mkApp4 (mkConst ``decide_eq_decide) p q left.appArg! right.appArg!
      return some (← mkAppM ``Iff.mpr #[same, mkApp4 (mkConst ``Iff.intro) p q forward backward])
    return none

/-- A proof of `lean = application` when `lean` decides whether two bytes of an enumeration `E` are the same number
and `application` is `decide (x = y)` of the values: the C function of a derived `DecidableEq`. From `byteFact?`
and `E.ofNat_ctorIdx`, which Lean derives with the instance. `none` for other terms. -/
def enumerationDecision? (lean application : Expr) : MetaM (Option Expr) := do
  let (left, right) := (lean.headBeta, application.headBeta)
  unless left.isAppOfArity ``Decidable.decide 2 && right.isAppOfArity ``Decidable.decide 2 do return none
  let (p, q) := (left.getArg! 0, right.getArg! 0)
  let some (type, x, y) := q.eq? | return none
  let .const name [] := type | return none
  let inverse := name.str "ofNat_ctorIdx"
  unless (← getEnv).contains inverse do return none
  let some (casesOn, constructors) := (← LeanScalar.ofType? type).bind (·.cases?) | return none
  let number (z : Expr) := mkApp (mkConst ``UInt8.toNat) (enumByte name z)
  unless ← withReducible (isDefEq p (← mkEq (number x) (number y))) do return none
  let fact ← withLocalDeclD `z type fun z => do
    let some fact ← byteFact? (z, casesOn, constructors) | return none
    return some (← mkLambdaFVars #[z] fact)
  let some fact := fact | return none
  let back (z : Expr) := mkApp (mkConst inverse) z
  let forward ← withLocalDeclD `h p fun h => do
    let same ← mkEqTrans (← mkEqTrans (← mkEqSymm (mkApp fact x)) h) (mkApp fact y)
    let values ← mkCongrArg (mkConst (name.str "ofNat")) same
    mkLambdaFVars #[h] (← mkEqTrans (← mkEqTrans (← mkEqSymm (back x)) values) (back y))
  let backward ← withLocalDeclD `h q fun h => do
    mkLambdaFVars #[h] (← mkCongrArg (.lam `z type (number (.bvar 0)) .default) h)
  let same := mkApp4 (mkConst ``decide_eq_decide) p q left.appArg! right.appArg!
  return some (← mkAppM ``Iff.mpr #[same, mkApp4 (mkConst ``Iff.intro) p q forward backward])

/-- A proof of `lean = application` in a branch of `context` (`returnEquation` with
`context.truths`): by `Eq.refl` at the closed terms that the truth values bind
(`closedEquation?`), by `enumerationDecision?`, otherwise `Rewritten.equation` of the body that the
splits around the branch rewrote (`RewrittenCell.get`), when it is the body of `application`. -/
def branchEquation (context : Context) (lean application : Expr) : MetaM Expr := do
  if let some proof ← closedEquation? context.hypotheses lean application then return proof
  if let some proof ← enumerationDecision? lean application then return proof
  if let some cell := context.rewritten then
    if cell.application == application then
      if let some rewritten ← cell.get then return ← rewritten.equation lean
  returnEquation lean application context.truths

/-- The form `r` in which the return equations meet a term `t` of calls (the returned result of a
call, `returnedEquation?`; the `Bool` result of a call that the C file tests, `byteTerms`), with a
proof of `t = r`: in `t`, the definitions that `returnEquation` unfolds in the body of the returned
function `f` of `context` (`unfoldsInReturn` of the module of `f`) unfolded by `deltaExpand` (which
the kernel checks by `δ`), then rewritten by `simp` with the rules of the truth values around the
branch (`returnSimp` with the theorems of `context.truths`; `Truths.start` before the first split).
`none` when `context` returns no application of a function or when the form is `t` itself. -/
def Context.callEquation? (context : Context) (t : Expr) : MetaM (Option (Expr × Expr)) := do
  unless context.returned.isAppOfArity ``scalarValue 1 do return none
  let .const f _ := (decodeArgument context.result context.returned.appArg!).getAppFn
    | return none
  let env ← getEnv
  let unfolded ← deltaExpand t (unfoldsInReturn env (env.getModuleIdxFor? f))
  let truths ← match context.truths with
    | some truths => pure truths
    | none => Truths.start
  let result ← returnSimp truths.theorems unfolded
  if result.expr == t then return none
  let proof := result.proof?.getD (← mkEqRefl unfolded)
  return some (result.expr, ← mkExpectedTypeHint proof (← mkEq t result.expr))

/-- The Lean term whose Clight value is the returned value `cast`: that of the entry, or in a branch of
a split on a condition a literal (`literalLean?`), with the proof of its equation. -/
def returnedTerm? (context : Context) (cast : Entry) :
    MetaM (Option (LeanScalar × Expr × Option Expr)) := do
  match cast.lean? with
  | some (scalar, lean) => return some (scalar, lean, none)
  | none => return (← literalLean? context cast).map fun (scalar, lean, h) => (scalar, lean, some h)

/-- Whether the call route looks for a proof of `cast.value = w`, where `w` is the returned value of the
goal: `w` is the value `scalarValue (encode (f parts))` of a scalar, `cast` has a Lean term
(`returnedTerm?`), and either the body of `f` is `folded` or the kernel does not check the equation by
`Eq.refl` (`needsEquation`). For a long body this question is a large part of the work of the check
itself, so it is asked once for each returned value, not again in the branches of `returnSplit?`. It is
not asked before a proof is tried when the compiler can have folded an operation of the body
(`RewrittenCell.folded`): the answer is then mostly no, and the work for a no grows with the square of
the number of operations around the folded one (30 million heartbeats for 40 additions around `x * 4`). -/
def asksEquation (context : Context) (folded : Bool) (cast : Entry) (w : Expr) : MetaM Bool := do
  if (← returnedTerm? context cast).isNone || !w.isAppOfArity ``scalarValue 1 then return false
  if folded then return true
  needsEquation cast.value w

/-- A proof of `cast.value = w`, where `w` is the returned value `scalarValue (encode (f parts))`
of the goal and `cast` is the Clight value of a Lean term `lean` of the type of `f parts`
(`returnedTerm?`; for a literal after its equation): `congrArg` of `returnEquation lean (f parts)`
with the truth values of the conditions in the branch; when that fails, as for the result `g a` of a
call whose body the truth values rewrite, try an injective payload comparison, then
`Eq.trans` of `g a = r` (`Context.callEquation?`) and `returnEquation r (f parts)`.
Return `none` when `cast` has no Lean term or no equation can be proved. -/
def returnedEquation? (context : Context) (cast : Entry) (w : Expr) : MetaM (Option Expr) := do
  let some (scalar, lean, literal?) ← returnedTerm? context cast | return none
  unless w.isAppOfArity ``scalarValue 1 do return none
  let application := decodeArgument scalar w.appArg!
  try
    let type ← inferType lean
    unless ← isDefEq type (← inferType application) do return none
    -- In a branch of a split, a failure of `simp` (also at the maximal recursion depth) leaves the
    -- value unproved.
    let leanEquation (lean : Expr) : MetaM Expr :=
      if context.hypotheses.isEmpty then returnEquation lean application else
        tryFresh (branchEquation context lean application) fun error =>
          outsideDerivation m!"the return equation in a branch fails: {error.toMessageData}"
    let equation ← try leanEquation lean catch error => do
      stepFails (.mkSimple "direct return equation") error
      let payload ← tryFresh (payloadDecision? lean application) fun failure => do
        stepFails (.mkSimple "payload equality") failure
        pure none
      if let some proof := payload then pure proof else do
        let some (form, call) ← context.callEquation? lean | throw error
        mkEqTrans call (← leanEquation form)
    let encode ← withLocalDeclD `t type fun t =>
      mkLambdaFVars #[t] (mkApp (mkConst ``scalarValue) (scalar.encode t))
    let congruence := mkAppN (mkConst ``congrArg [← getLevel type, ← getLevel context.valueType])
      #[type, context.valueType, lean, application, encode, equation]
    match literal? with
    | some h => return some (← mkEqTrans h congruence)
    | none => return some congruence
  catch error =>
    stepFails (.mkSimple "return equation") error
    return none

/-- The `Bool` conditions of `e` with free variables and no loose bound variables, after `zeta`:
`decide p` of each `if p` and `if h : p` (`b` of `if b = true`), `b` of each `bif b` and each
`decide p`. -/
partial def conditionTerms (e : Expr) (found : Array Expr) : Array Expr :=
  let found := match e.getAppFn, e.getAppNumArgs with
    | .const ``ite _, 5 | .const ``dite _, 5 =>
      let p := e.getArg! 1
      if p.isAppOfArity ``Eq 3 && (p.getArg! 0).isConstOf ``Bool &&
          (p.getArg! 2).isConstOf ``Bool.true then found.push (p.getArg! 1)
        else found.push (mkApp2 (mkConst ``Decidable.decide) p (e.getArg! 2))
    | .const ``cond _, 4 => found.push (e.getArg! 1)
    | .const ``Decidable.decide _, 2 => found.push e
    | _, _ => found
  match e with
  | .app f a => conditionTerms a (conditionTerms f found)
  | .lam _ t b _ | .forallE _ t b _ => conditionTerms b (conditionTerms t found)
  | .letE _ t v b _ => conditionTerms b (conditionTerms v (conditionTerms t found))
  | .mdata _ b | .proj _ _ b => conditionTerms b found
  | _ => found

/-- The conditions of the Lean function on the arguments `application`, `f parts`
(`conditionTerms` of its body with the definitions unfolded as `returnEquation` unfolds them,
`unfoldsInReturn`; of a recursive `f`, the body of its unfold equation, `bodyOf`), without
duplicates. -/
def leanConditions (application : Expr) : MetaM (List Expr) := do
  let .const f _ := application.getAppFn | return []
  let env ← getEnv
  let expanded ← if ← isRecursiveDefinition f then pure (← bodyOf application).1
    else deltaExpand application (unfoldsInReturn env (env.getModuleIdxFor? f))
  let expanded ← Meta.transform expanded (pre := fun e => match e with
    | .letE _ _ value body _ => return .visit (body.instantiate1 value)
    | _ => return .continue)
  let found := (conditionTerms expanded #[]).filter fun c => !c.hasLooseBVars && c.hasFVar
  return found.foldl (init := []) fun cs c => if cs.contains c then cs else cs ++ [c]

/-- The terms `s` of the subterms `t` of `e` with `select t = some s` that have free variables and
no loose bound variables, without duplicates, each subterm before the subterms in it. -/
partial def selectTerms (select : Expr → Option Expr) (e : Expr) (found : Array Expr := #[]) :
    Array Expr :=
  let found := match select e with
    | some s => if !s.hasLooseBVars && s.hasFVar && !found.contains s then found.push s else found
    | none => found
  match e with
  | .app f a => selectTerms select a (selectTerms select f found)
  | .lam _ t b _ | .forallE _ t b _ => selectTerms select b (selectTerms select t found)
  | .letE _ t v b _ =>
    selectTerms select b (selectTerms select v (selectTerms select t found))
  | .mdata _ b | .proj _ _ b => selectTerms select b found
  | _ => found

/-- The `decide p` subterms of `e` with free variables and no loose bound variables, without
duplicates (`selectTerms`). -/
def decideTerms (e : Expr) (found : Array Expr := #[]) : Array Expr :=
  selectTerms (fun t => if t.isAppOfArity ``Decidable.decide 2 then some t else none) e found

/-- The `Bool` terms `b` of the bytes `b.toUInt8` in `e` (`LeanScalar.encode`) that are not a
`decide p` (`decideTerms`), with free variables and no loose bound variables, without duplicates
(`selectTerms`): the `Bool` results of calls, which the C file holds and tests as bytes. -/
def byteTerms (e : Expr) : Array Expr :=
  selectTerms (fun t =>
    if t.isAppOfArity ``Bool.toUInt8 1 && !t.appArg!.isAppOfArity ``Decidable.decide 2 then
      some t.appArg!
    else none) e

/-- The truth values in the branch `h : c = value` of a split on a `Bool` term `c` (`boolSplit`):
`h`, `p` or `¬ p` for `c = decide p`, and the same for a condition `lean?` of the Lean function
that is definitionally equal to `c` (`conditionSplit?`). -/
def truthsOf (c : Expr) (lean? : Option Expr) (value : Bool) (h : Expr) : MetaM (List Expr) := do
  let ofDecide (d : Expr) (h : Expr) : List Expr :=
    if d.isAppOfArity ``Decidable.decide 2 then
      [mkApp3 (mkConst (if value then ``of_decide_eq_true else ``of_decide_eq_false))
        (d.getArg! 0) (d.getArg! 1) h]
    else []
  let mut hypotheses := h :: ofDecide c h
  if let some lean := lean? then
    unless lean == c do
      let hint ← mkExpectedTypeHint h (← mkEq lean (toExpr value))
      hypotheses := hypotheses ++ hint :: ofDecide lean hint
  return hypotheses

/-- A proof of the proposition `goal` by a split (`dite`) on `c = true` for a `Bool` term `c`:
`side value h` in the branch with `h : c = value` (`Bool.of_not_eq_true` in the `else` branch). -/
def boolSplit (c goal : Expr) (side : Bool → Expr → MetaM Expr) : MetaM Expr := do
  let isTrue ← mkEq c (mkConst ``Bool.true)
  let thenProof ← withLocalDeclD `h isTrue fun h => do mkLambdaFVars #[h] (← side true h)
  let elseProof ← withLocalDeclD `h (mkNot isTrue) fun h => do
    mkLambdaFVars #[h] (← side false (mkApp2 (mkConst ``Bool.of_not_eq_true) c h))
  let decidable := mkApp2 (mkConst ``instDecidableEqBool) c (mkConst ``Bool.true)
  return mkAppN (mkConst ``dite [0]) #[goal, isTrue, decidable, thenProof, elseProof]

/-- The truth value `h : c = value` of a `Bool` term `c` that is not a `decide p` (the result of a
call, `byteTerms`) in the form `r` in which the return equations meet `c`
(`Context.callEquation?`, `p : c = r`): `Eq.trans` of `Eq.symm p` and `h`. `none` when `c` has no
such form or when it is the literal `value`. -/
def Context.boolTruth? (context : Context) (c : Expr) (value : Bool) (h : Expr) :
    MetaM (Option Expr) := do
  let some (r, proof) ← context.callEquation? c | return none
  if r == toExpr value then return none
  return some (← mkEqTrans (← mkEqSymm proof) h)

/-- A proof of `goal`, the `CallsReturn` of a branch whose truth value `option` (`boolValue` of the
value of its condition) the arguments do not compute, by a split (`boolSplit`) on a term
`c = true`, where `c` is a `decide p` in `option` (`decideTerms`; first those that are
definitionally equal to a condition of the Lean function, `context.conditions`, where the
conditions that decide `p` itself are tried before the others), and after them a
`Bool` result of a call in `option` (`byteTerms`), such that `option` computes `some d` for a
literal `d` when `c` is `true` and when it is `false`: in each branch, `branch d hypotheses hbool`
with the truth values `hypotheses` of `c` (`c = value`, `p` or `¬ p`, and the same for the
condition of the Lean function; for the result of a call, also `Context.boolTruth?`) and the proof
`hbool` of `∀ memory, option = some d` (`Eq.ndrec` of `Eq.refl` along `c = value`). `none` when
there is no such term. -/
def conditionSplit? (context : Context) (option goal : Expr)
    (branch : Bool → List Expr → Expr → MetaM Expr) : MetaM (Option Expr) := do
  let memory := context.memory.fvarId!
  let terms := (decideTerms option).filter fun c => !c.containsFVar memory
  let results := (byteTerms option).filter fun c => !c.containsFVar memory
  let mut matched := #[]
  let mut others := #[]
  for c in terms do
    let (same, rest) := context.conditions.partition fun lean =>
      lean.isAppOfArity ``Decidable.decide 2 && lean.getArg! 0 == c.getArg! 0
    let lean? ← (same ++ rest).findM? fun lean => do
      return lean == c || (← withNewMCtxDepth (isDefEq c lean))
    if lean?.isSome then matched := matched.push (c, lean?) else others := others.push (c, lean?)
  for (c, lean?) in matched ++ others ++ results.map (·, none) do
    if let some proof ← splitOn c lean? then return some proof
  return none
where
  /-- The split on `c = true`, when `option` computes a literal at `c := true` and `c := false`. -/
  splitOn (c : Expr) (lean? : Option Expr) : MetaM (Option Expr) := do
    let bool := mkConst ``Bool
    let optionBool := mkApp (mkConst ``Option [0]) bool
    let rebuild (z : Expr) : Expr := option.replace fun t => if t == c then some z else none
    let decisionOf (value : Bool) : MetaM (Option Bool) := do
      let result ← whnf (rebuild (toExpr value))
      unless result.isAppOfArity ``Option.some 2 do return none
      match ← whnf result.appArg! with
      | .const ``Bool.true _ => return some true
      | .const ``Bool.false _ => return some false
      | _ => return none
    let some whenTrue ← decisionOf true | return none
    let some whenFalse ← decisionOf false | return none
    let side (value decision : Bool) (h : Expr) : MetaM Expr := do
      -- `h : c = value`
      let literal := toExpr value
      let some_ := mkApp2 (mkConst ``Option.some [0]) bool (toExpr decision)
      let motive ← withLocalDeclD `z bool fun z => do
        mkLambdaFVars #[z] (mkApp3 (mkConst ``Eq [1]) optionBool (rebuild z) some_)
      let symm := mkApp4 (mkConst ``Eq.symm [1]) bool c literal h
      let transported := mkAppN (mkConst ``Eq.ndrec [0, 1])
        #[bool, literal, motive, mkApp2 (mkConst ``Eq.refl [1]) optionBool some_, c, symm]
      let hbool ← mkLambdaFVars #[context.memory] transported
      let truths ← truthsOf c lean? value h
      let result? ← if c.isAppOfArity ``Decidable.decide 2 then pure none
        else context.boolTruth? c value h
      branch decision (truths ++ result?.toList) hbool
    return some (← boolSplit c goal fun value h =>
      side value (if value then whenTrue else whenFalse) h)

/-- A proof of `cast.value = w`, which the kernel does not check by `Eq.refl` (`asksEquation`):
`returnedEquation?`, or by splits (`boolSplit`) on the `decide p` terms `c` of the returned Lean term
(`decideTerms`, without the memory; at most `depth` nested): in each branch, `returnedEquation?` with
the truth values of `c` (`truthsOf`), which decide the `match` or the `if` of the body of the
function that the returned term computes (`ows c := c matches ' ' | '\t'` returns
`decide (c.val = 9)` where `c.val ≠ 32`); a branch that the truth values exclude
(`Context.excluded?`) by `False.elim`. `none` when a branch has no equation. -/
partial def returnSplit? (context : Context) (cast : Entry) (w : Expr) (depth : Nat := 2) :
    MetaM (Option Expr) := do
  if let some equation ← returnedEquation? context cast w then return some equation
  let some (_, lean) := cast.lean? | return none
  if depth == 0 then return none
  let memory := context.memory.fvarId!
  let goal ← mkEq cast.value w
  for c in (decideTerms lean).filter fun c => !c.containsFVar memory do
    let proof? ← observing? <| boolSplit c goal fun value h => do
      let assumed ← context.assume (← truthsOf c none value h)
      if let some excluded := assumed.excluded? then return ← mkFalseElim goal excluded
      let some proof ← returnSplit? assumed cast w (depth - 1)
        | outsideDerivation m!"no return equation in a branch"
      return proof
    if let some proof := proof? then return some proof
  return none

/-- The proof that no parameter or local variable of the function of `context` is named
`identifier` (the field `absent` of `CallTarget` and `ExternalTarget`):
`EndToEnd.not_mem_of_natDisjointCheck_map` at the numbers `Clight.Positive.toNat` of the names,
which the kernel compares as literals, one step for each name. -/
def absentProof (context : Context) (identifier : Clight.Ident) : MetaM Expr := do
  let identType := mkConst ``Clight.Ident
  let names ← mkAppM ``List.map #[← mkAppOptM ``Prod.fst #[identType, mkConst ``Clight.CType],
    ← mkAppM ``HAppend.hAppend #[mkApp (mkConst ``Clight.Function.parameters) context.functionE,
      mkApp (mkConst ``Clight.Function.variables) context.functionE]]
  let identifierE := quote identifier
  let nil := mkApp (mkConst ``List.nil [0]) identType
  return mkAppN (mkConst ``EndToEnd.not_mem_of_natDisjointCheck_map [0])
    #[identType, mkConst ``Clight.Positive.toNat, mkApp3 (mkConst ``List.cons [0]) identType
        identifierE nil, names,
      mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true), identifierE,
      mkApp3 (mkConst ``List.Mem.head [0]) identType identifierE nil]

/-- The derivation that the statement `targetE` of the label of the jump `loop`, followed by
`afterE`, returns `context.returned` from the reader `var` at the jump: the derivation of
`loop.jump`, which returns `scalarValue (encode (f b))` for the call `f b` that the jump makes, cast
along `congrArg` of the equation `f b = f a` of that call with the returned application `f a` in
the branch of the jump (`branchEquation`). -/
def loopRest (context : Context) (loop : LoopJump)
    (variables : List (Clight.Ident × Clight.CType × Entry)) (var tempsE targetE afterE : Expr) :
    MetaM Expr := do
  let w := context.returned
  unless w.isAppOfArity ``scalarValue 1 do
    outsideDerivation m!"the jump to the start of the body returns {w}, not the value of a scalar"
  let (lean, proof) ← loop.jump variables var tempsE context.hypotheses
  let application := decodeArgument context.result w.appArg!
  let type ← inferType lean
  let equation ← branchEquation context lean application
  let valueType := context.valueType
  let encode ← withLocalDeclD `t type fun t =>
    mkLambdaFVars #[t] (mkApp (mkConst ``scalarValue) (context.result.encode t))
  let congruence := mkAppN (mkConst ``congrArg [← getLevel type, ← getLevel valueType])
    #[type, valueType, lean, application, encode, equation]
  let base := #[context.program, context.runtime, context.functionE, var]
  let motive ← withLocalDeclD `w valueType fun x => mkLambdaFVars #[x]
    (mkAppN (mkConst ``CallsReturn) (base ++ #[targetE, afterE, tempsE, x]))
  return mkAppN (mkConst ``Eq.ndrec [.zero, ← getLevel valueType])
    #[valueType, (mkApp encode lean).headBeta, motive, proof, w, congruence]

/-- The `CallsReturn` derivation of `statement` (the term `statementE`) followed by `pending` (the
term `pendingE`) from the variables `variables` (the reader `var`) and the temporaries `temps` (the
term `tempsE`), which returns `context.returned`. `statementE` and `pendingE` are the quoted
`statement` and `pending` (`quote`): the body is quoted once (`callsReturn`), and each statement
below it is the subterm of its quoted parent, so the derivation shares the quoted terms (`quote`
costs about 0.2 ms for each identifier (`Quote.quoteSourceIdentifiers`), and quoting the rest of the
body again at each statement made the derivation of a chain of `k` branches cost time in
`k ^ 2`). A switch continues at the statements from the case that its argument selects
(`CallsReturn.switch`, `selectedCases`). A `goto` (a jump to a join point) continues at the
statements from its label (`CallsReturn.goto`, the statements that `ClosureRoute.labeled?` finds,
each a subterm of the body quoted again); a goto into the statement of its own label (`jumpsTo`) is the jump of `loop?` when
the label is its label (`loopRest`) and is rejected otherwise, and any other cycle of gotos stops at
the recursion depth (`withIncRecDepth`). A branch of a split on a condition (`conditionSplit?`) that
the truth values of the splits around it exclude (`Context.excluded?`, as `x.val = 955` excludes
`¬ 913 ≤ x.val` after a jump) is closed by `False.elim` and not explored. -/
partial def callsReturnFromWith (loop? : Option LoopJump) (context : Context)
    (variables : List (Clight.Ident × Clight.CType × Entry)) (var : Expr)
    (temps : List (Clight.Ident × Entry)) (tempsE : Expr) (statement : Clight.Statement)
    (pending : List Clight.Statement) (statementE pendingE : Expr) : MetaM Expr := do
  let base := #[context.program, context.runtime, context.functionE, var]
  let w := context.returned
  let valueType := context.valueType
  let setTemp (x value : Expr) : Expr :=
    mkApp4 (mkConst ``ClightSemantics.TempEnvironment.set) context.model tempsE x value
  let skipE := quote Clight.Statement.skip
  match statement with
  | .sequence first second =>
    let firstE := statementE.getArg! 0
    let secondE := statementE.getArg! 1
    let restE := mkApp3 (mkConst ``List.cons [0]) (toTypeExpr Clight.Statement) secondE pendingE
    let rest ← callsReturnFromWith loop? context variables var temps tempsE first (second :: pending) firstE
      restE
    return mkAppN (mkConst ``CallsReturn.sequence)
      (base ++ #[firstE, secondE, pendingE, tempsE, w, rest])
  | .label _ body =>
    let bodyE := statementE.getArg! 1
    let rest ← callsReturnFromWith loop? context variables var temps tempsE body pending bodyE pendingE
    return mkAppN (mkConst ``CallsReturn.label)
      (base ++ #[statementE.getArg! 0, bodyE, pendingE, tempsE, w, rest])
  | .skip =>
    let next :: pending' := pending | throwError "the body ends without a return"
    let nextE := pendingE.getArg! 1
    let pendingE' := pendingE.getArg! 2
    let rest ← callsReturnFromWith loop? context variables var temps tempsE next pending' nextE pendingE'
    return mkAppN (mkConst ``CallsReturn.next)
      (base ++ #[nextE, pendingE', tempsE, w, rest])
  | .setTemp x value =>
    let xE := statementE.getArg! 0
    let entry ← evalEntry context variables temps value
    let hvalue ← everyMemory context valueType entry.value
    let rest ← callsReturnFromWith loop? context variables var ((x, entry) :: temps) (setTemp xE entry.value)
      .skip pending skipE pendingE
    return mkAppN (mkConst ``CallsReturn.setTemp)
      (base ++ #[xE, statementE.getArg! 1, pendingE, tempsE, entry.value, w, hvalue, rest])
  | .call (some result) (.variable identifier _) args =>
    let entries ← args.mapM fun argument => do
      return (argument, ← evalEntry context variables temps argument)
    let (callee, calleeE, member, hcallee, resultLean?) ←
      match context.callees.find? (·.1 == identifier) with
      | some (_, callee) => do
        let scalars := callee.signature.scalars.toList
        unless scalars.length == args.length do
          throwError "the call of {callee.name} has {args.length} arguments"
        let parts ← (scalars.zip entries).mapM fun (scalar, _, entry) => argumentOf scalar entry
        let a ← tupleOf parts
        let memberType ← inferType (mkApp (mkConst ``Closing.Input.function_mem) callee.input)
        let .forallE _ lookupType _ _ ← whnfR memberType | throwError "unexpected statement"
        let some (_, _, lookupRight) := lookupType.eq? | throwError "unexpected statement"
        let member := mkApp2 (mkConst ``Closing.Input.function_mem) callee.input
          (← mkEqRefl lookupRight)
        let levels := (← getConstInfo callee.computes).levelParams.map Level.param
        pure (callee.function, callee.functionE, member,
          mkAppN (mkConst callee.computes levels)
            (callee.erased ++ (if context.boundRuntime then
              #[context.runtime] ++ context.runtimeArgs ++ #[a] else #[a])),
          some (callee.signature.result, (mkApp callee.signature.fn a).headBeta))
      | none => do
        let some header := context.headers.find? (·.identifier == identifier)
          | throwError "the call of {repr identifier} has no callee theorem"
        let (hcallee, resultLean?) ← headerComputes context header (entries.map (·.2))
        pure (header.function, quote header.function, header.member, hcallee, resultLean?)
    let calleeType ← whnfR (← inferType hcallee)
    let vs := calleeType.getArg! 3
    let v := calleeType.getArg! 4
    let absent ← absentProof context identifier
    let identifierE := (statementE.getArg! 1).getArg! 0
    let target := mkAppN (mkConst ``CallTarget.mk)
      #[context.program, context.functionE, identifierE, calleeE, context.namesNodup, member,
        absent]
    let (values, hargs) ← argumentsProof context var tempsE entries
      (callee.parameters.map Prod.snd)
    let hargs ← argumentsTo context values vs hargs (entries.map (·.2.word?))
    let resultE := (statementE.getArg! 0).getArg! 1
    let rest ← callsReturnFromWith loop? context variables var
      ((result, { value := v, lean? := resultLean? }) :: temps)
      (setTemp resultE v) .skip pending skipE pendingE
    return mkAppN (mkConst ``CallsReturn.call)
      (base ++ #[resultE, identifierE, calleeE, statementE.getArg! 2, pendingE, tempsE, vs, v, w,
        target, hargs, hcallee, rest])
  | .call none (.variable identifier _) args =>
    let some external := context.externals.find? (·.identifier == identifier)
      | outsideDerivation m!"the call of {repr identifier} for its effect is not a call of an external \
          function of the runtime interface of the route"
    let entries ← args.mapM fun argument => do
      return (argument, ← evalEntry context variables temps argument)
    let (values, hargs) ← argumentsProof context var tempsE entries external.argumentTypes
    let (v, hcall) ← external.call (entries.map (·.2))
    let identifierE := (statementE.getArg! 1).getArg! 0
    let target := mkAppN (mkConst ``ExternalTarget.mk)
      #[context.program, context.functionE, identifierE, quote external.externalFunction,
        quote external.argumentTypes, quote external.resultType, quote external.convention,
        context.namesNodup, external.member, ← absentProof context identifier]
    let rest ← callsReturnFromWith loop? context variables var temps tempsE .skip pending skipE pendingE
    return mkAppN (mkConst ``CallsReturn.external)
      (base ++ #[mkApp (mkConst ``Option.none [0]) (mkConst ``Clight.Ident), identifierE,
        quote external.externalFunction, quote external.argumentTypes, quote external.resultType,
        quote external.convention, statementE.getArg! 2, pendingE, tempsE, values, v, w, target,
        hargs, hcall, rest])
  | .assign (.variable x type) value =>
    let some hlocal ← context.localProof? x type
      | outsideDerivation m!"the assignment is not to a local variable of its type"
    -- A scalar local by `CallsReturn.assign`, an object-pointer local by
    -- `CallsReturn.assignDeclared` (`ByValueType.pointer`).
    let pointer? := match type with
      | .pointer .. => byValueTypeProof? type
      | _ => none
    unless scalarTypeBEq type type || pointer?.isSome do
      outsideDerivation m!"the assigned variable is not of a scalar or a pointer type"
    let entry ← evalEntry context variables temps value
    let hvalue ← everyMemory context valueType entry.value
    let (cast, hcast) ← castProof context entry value.typeOf type
    if let some byValue := pointer? then
      let var' := mkAppN (mkConst ``setDeclaredVariable)
        #[valueType, var, quote x, quote type, cast.value]
      let rest ← callsReturnFromWith loop? context ((x, type, cast) :: variables) var' temps tempsE .skip
        pending skipE pendingE
      return mkAppN (mkConst ``CallsReturn.assignDeclared)
        (base ++ #[quote x, quote type, statementE.getArg! 1, pendingE, tempsE, entry.value,
          cast.value, w, hlocal, byValue, hvalue, hcast, rest])
    let var' := mkAppN (mkConst ``setVariable)
      #[valueType, var, quote x, quote type, cast.value]
    let byValue := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
    let rest ← callsReturnFromWith loop? context ((x, type, cast) :: variables) var' temps tempsE .skip
      pending skipE pendingE
    return mkAppN (mkConst ``CallsReturn.assign)
      (base ++ #[quote x, quote type, statementE.getArg! 1, pendingE, tempsE, entry.value,
        cast.value, w, hlocal, byValue, hvalue, hcast, rest])
  | .ifThenElse condition thenBranch elseBranch =>
    let entry ← evalEntry context variables temps condition
    let option := mkAppN (mkConst ``ClightSemantics.Model.boolValue)
      #[context.model, entry.value, quote condition.typeOf, context.memory]
    let hcondition ← everyMemory context valueType entry.value
    let decided ← try
        let decision ← whnf (← someValue context option m!"the truth value of a condition")
        match decision with
        | .const ``Bool.true _ | .const ``Bool.false _ => pure (Except.ok decision)
        | _ => outsideDerivation m!"the condition of a branch is not decided by the arguments: \
            {← ppExpr decision}"
      catch error => pure (Except.error error)
    if let .error error := decided then
      -- A condition of the Lean function decides the branch: split on it (`conditionSplit?`).
      let goal := mkAppN (mkConst ``CallsReturn) (base ++ #[statementE, pendingE, tempsE, w])
      let split? ← optionalDerivation <| conditionSplit? context option goal fun value hypotheses hbool => do
            let assumed ← context.assume hypotheses
            -- A branch that the truth values exclude: by `False.elim`.
            if let some excluded := assumed.excluded? then return ← mkFalseElim goal excluded
            let branch := if value then thenBranch else elseBranch
            let rest ← callsReturnFromWith loop? assumed variables var temps tempsE
              branch pending (statementE.getArg! (if value then 1 else 2)) pendingE
            return mkAppN (mkConst ``CallsReturn.ifThenElse)
              (base ++ #[statementE.getArg! 0, statementE.getArg! 1, statementE.getArg! 2,
                pendingE, tempsE, entry.value, toExpr value, w, hcondition, hbool, rest])
      let some split := split?.join | throw error
      return split
    let decision := match decided with
      | .ok decision => decision
      | .error _ => mkConst ``Bool.false
    let (branch, branchE) := match decision with
      | .const ``Bool.true _ => (thenBranch, statementE.getArg! 1)
      | _ => (elseBranch, statementE.getArg! 2)
    let hbool ← everyMemory context (mkConst ``Bool) decision
    let rest ← callsReturnFromWith loop? context variables var temps tempsE branch pending branchE pendingE
    return mkAppN (mkConst ``CallsReturn.ifThenElse)
      (base ++ #[statementE.getArg! 0, statementE.getArg! 1, statementE.getArg! 2, pendingE,
        tempsE, entry.value, decision, w, hcondition, hbool, rest])
  | .switch discriminant cases =>
    -- The statements from the case that the switch argument selects to the end of the cases
    -- (`selectedCases`), with no pending statement: the selected case returns.
    let entry ← evalEntry context variables temps discriminant
    let (u, argument, hdiscriminant, hargument) ← switchArgumentOf context entry discriminant
    let (selected, selectedE) := selectedCases argument cases (statementE.getArg! 1)
    let nilE := mkApp (mkConst ``List.nil [0]) (toTypeExpr Clight.Statement)
    let rest ← callsReturnFromWith loop? context variables var temps tempsE selected [] selectedE
      nilE
    return mkAppN (mkConst ``CallsReturn.switch)
      (base ++ #[statementE.getArg! 0, statementE.getArg! 1, pendingE, tempsE, u, toExpr argument,
        w, hdiscriminant, hargument, rest])
  | .goto label =>
    -- The statements from the label (`ClosureRoute.labeled?`, as `findLabel` finds them). A goto
    -- into the statement of its label (`jumpsTo`) is the jump of `loop?` back to the start of the
    -- body when the label is its label (`loopRest`), and would otherwise unfold a loop without
    -- end; so would a cycle of gotos, which `withIncRecDepth` stops.
    let body := context.function.body
    let some (target, targetE, after) ← ClosureRoute.labeled? label body (quote body) []
      | throwError "the body has no label {identifierText label} of a goto"
    let statementType := toTypeExpr Clight.Statement
    let afterE := after.foldr (init := mkApp (mkConst ``List.nil [0]) statementType)
      fun (_, e) rest => mkApp3 (mkConst ``List.cons [0]) statementType e rest
    let rest ← match loop?.filter (·.label == label) with
      | some loop => loopRest context loop variables var tempsE targetE afterE
      | none =>
        if jumpsTo label target then
          outsideDerivation m!"the goto of the label {identifierText label} is in the statement of the \
            label: a loop"
        withIncRecDepth <| callsReturnFromWith loop? context variables var temps tempsE target
          (after.map (·.1)) targetE afterE
    let continuationType := mkApp (mkConst ``ClightSemantics.Continuation) context.model
    let hfind ← withLocalDeclD `continuation continuationType fun continuation => do
      let found ← mkAppM ``Prod.mk
        #[targetE, ← mkAppM ``pendingContinuation #[afterE, continuation]]
      mkLambdaFVars #[continuation] (← mkEqRefl (← mkAppM ``Option.some #[found]))
    return mkAppN (mkConst ``CallsReturn.goto)
      (base ++ #[statementE.getArg! 0, pendingE, tempsE, targetE, afterE, w, hfind, rest])
  | .return (some value) =>
    let entry ← evalEntry context variables temps value
    let hvalue ← everyMemory context valueType entry.value
    let returnType := context.function.returnType
    let (cast, hcast) ← castProof context entry value.typeOf returnType
    let h := mkAppN (mkConst ``execStmt?_return_of_cast)
      #[context.model, var, quote returnType, tempsE, (statementE.getArg! 0).getArg! 1, entry.value,
        cast.value, hvalue, hcast]
    let folded ← context.rewritten.elim (pure false) (·.folded)
    let asked ← asksEquation context folded cast w
    let equation? ← if asked then returnSplit? context cast w else pure none
    let some equation := equation?
      | -- A value whose check the kernel is not asked (`kernelNotAsked`) goes to it only when
        -- `isDefEq` checks it (`boundedDefEq`).
        if ← kernelNotAsked cast.value w then
          unless ← boundedDefEq cast.value w do
            outsideDerivation m!"the returned value is not checked to be that of the Lean function, since the \
              kernel is not asked about a sum or a product with a numeral of 2 ^ 12 or more:\
              {indentExpr cast.value}\nand{indentExpr w}"
        else if asked then
          -- The kernel has answered no, or is asked now for a `folded` body. It would repeat that work
          -- on the whole derivation.
          if ← pure !folded <||> needsEquation cast.value w then
            outsideDerivation m!"the returned value is not that of the Lean function by definition, and there \
              is no proof that the two are equal:{indentExpr cast.value}\nand{indentExpr w}"
        return mkAppN (mkConst ``CallsReturn.tail) (base ++ #[statementE, pendingE, tempsE, w, h])
    -- `Eq.ndrec (CallsReturn.tail h : CallsReturn ... cast.value) equation`
    let tail := mkAppN (mkConst ``CallsReturn.tail)
      (base ++ #[statementE, pendingE, tempsE, cast.value, h])
    let motive ← withLocalDeclD `w valueType fun x => mkLambdaFVars #[x]
      (mkAppN (mkConst ``CallsReturn) (base ++ #[statementE, pendingE, tempsE, x]))
    return mkAppN (mkConst ``Eq.ndrec [.zero, ← getLevel valueType])
      #[valueType, cast.value, motive, tail, w, equation]
  | _ => outsideDerivation m!"the statement is not a sequence, a label, a skip, a temporary or scalar \
      variable assignment, a call of a global function with a result, a branch, a switch, a goto \
      or a return of a value"

/-- `callsReturnFromWith` with no jump back to the start of the body: a goto into the statement of
its own label is rejected. Opaque: it runs, and no proof unfolds it. -/
opaque callsReturnFrom (context : Context)
    (variables : List (Clight.Ident × Clight.CType × Entry)) (var : Expr)
    (temps : List (Clight.Ident × Entry)) (tempsE : Expr) (statement : Clight.Statement)
    (pending : List Clight.Statement) (statementE pendingE : Expr) : MetaM Expr :=
  callsReturnFromWith none context variables var temps tempsE statement pending statementE pendingE

/-- The implementation of `callsReturn`: `callsReturnFrom` at the terms `quote statement` and
`quote pending`. -/
def callsReturnQuoted (context : Context) (variables : List (Clight.Ident × Clight.CType × Entry))
    (var : Expr) (temps : List (Clight.Ident × Entry)) (tempsE : Expr)
    (statement : Clight.Statement) (pending : List Clight.Statement) : MetaM Expr :=
  callsReturnFrom context variables var temps tempsE statement pending (quote statement)
    (quote pending)

/-- The `CallsReturn` derivation of `statement` followed by `pending` from the variables
`variables` (the reader `var`) and the temporaries `temps` (the term `tempsE`), which returns
`context.returned`. An opaque constant implemented by `callsReturnQuoted` (`callsReturnFrom` at the
terms `quote statement` and `quote pending`). -/
@[implemented_by callsReturnQuoted]
opaque callsReturn (context : Context) (variables : List (Clight.Ident × Clight.CType × Entry))
    (var : Expr) (temps : List (Clight.Ident × Entry)) (tempsE : Expr)
    (statement : Clight.Statement) (pending : List Clight.Statement) : MetaM Expr

/-- The Clight argument of an erased parameter: `lean_box(0)`, the `long` word `taggedWord 0`. -/
def erasedArgument : Expr :=
  mkApp (mkConst ``Concrete.Value.long)
    (mkApp (mkConst ``CompCert.V318.Concrete.Runtime.taggedWord) (mkNatLit 0))

/-- The proof that `erasedArgument` is a casted value of a parameter of the pointer type `type`
(`castedValue_of_canonical`; `Scalar.CanonicalFor` holds for a `long` at a pointer type). -/
def erasedCasted (program runtime : Expr) (type : Clight.CType) : Expr :=
  mkAppN (mkConst ``castedValue_of_canonical)
    #[program, runtime, quote type, erasedArgument, mkConst ``trivial]

/-- The proof that the parameters `parameters` of a Clight function have by-value types,
`∀ parameter ∈ parameters, ClightSemantics.ByValueType parameter.2`, parameter by parameter
(`List.forall_mem_cons`, `byValueTypeProof?`), for parameters of pointer types as well, which
`byValueType_of_all` does not take. -/
def byValueParametersProof (parameters : List (Clight.Ident × Clight.CType)) : MetaM Expr := do
  let α := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Clight.Ident) (mkConst ``Clight.CType)
  let p ← withLocalDeclD `parameter α fun x => do
    mkLambdaFVars #[x] (mkApp (mkConst ``ClightSemantics.ByValueType) (← mkAppM ``Prod.snd #[x]))
  let rec go : List (Clight.Ident × Clight.CType) → MetaM Expr
    | [] => return mkApp2 (mkConst ``List.forall_mem_nil [0]) α p
    | (x, type) :: rest => do
      let some head := byValueTypeProof? type
        | outsideDerivation m!"a parameter type is not a by-value type"
      let iff := mkAppN (mkConst ``List.forall_mem_cons [0]) #[α, p, quote (x, type), quote rest]
      mkAppM ``Iff.mpr #[iff, ← mkAppM ``And.intro #[head, ← go rest]]
  go parameters

/-- The slots of the parameters of `node`: for each parameter of its Clight function, `none` when
it is erased, otherwise its scalar and its Lean value among `parts`. -/
def Node.slotsOf (node : Node) (parts : List Expr) : List (Option (LeanScalar × Expr)) :=
  let rec go : List Bool → List (LeanScalar × Expr) → List (Option (LeanScalar × Expr))
    | true :: slots, values => none :: go slots values
    | false :: slots, value :: values => some value :: go slots values
    | _, _ => []
  if node.slots.isEmpty then (node.signature.scalars.toList.zip parts).map some
  else go node.slots (node.signature.scalars.toList.zip parts)

/-- The proof that the arguments are casted values of the parameters `types`, from the slots of
the parameters (`Node.slotsOf`): `castedLemma` at a scalar, and at a small `Int`, whose parameter
has an object type, and at an erased parameter `castedValue_of_canonical` on the `long` value
(`erasedCasted`). -/
def castedProof (program runtime : Expr) :
    List (Option (LeanScalar × Expr)) → List Clight.CType → MetaM Expr
  | slot :: slots, type :: types => do
    let head := match slot with
      | some (scalar, x) =>
        if scalar.isTagged then mkAppN (mkConst ``castedValue_of_canonical)
          #[program, runtime, quote type,
            mkApp (mkConst ``scalarValue) (scalar.encode x), mkConst ``trivial]
        else castedLemma program runtime scalar x
      | none => erasedCasted program runtime type
    let rest ← castedProof program runtime slots types
    return mkApp4 (mkConst ``And.intro) (← inferType head) (← inferType rest) head rest
  | _, _ => return mkConst ``True.intro

/-- The Clight arguments of `node` for the Lean values `parts` of its parameters that are not
erased: `List.map scalarValue [encode part, ...]`, or with erased parameters the list of
`scalarValue (encode part)` and `erasedArgument` in the order of the parameters. -/
def Node.arguments (node : Node) (parts : List Expr) : MetaM Expr := do
  if node.slots.any id then
    return ← mkListLit (mkConst ``Concrete.Value) ((node.slotsOf parts).map fun
      | some (scalar, x) => mkApp (mkConst ``scalarValue) (scalar.encode x)
      | none => erasedArgument)
  let encoded ← mkListLit (mkConst ``CertiLean.Runtime.Scalar)
    ((node.signature.scalars.toList.zip parts).map fun (scalar, x) => scalar.encode x)
  return mkApp4 (mkConst ``List.map [0, 0]) (mkConst ``CertiLean.Runtime.Scalar)
    (mkConst ``Concrete.Value) (mkConst ``scalarValue) encoded

/-- The Lean values of the parameters that are not erased of `node` from its Clight arguments
`arguments` (`Node.arguments`) after `casesProve` (`decodeArgument`). -/
def Node.decodeArguments (node : Node) (arguments : Expr) : List Expr :=
  let scalars := node.signature.scalars.toList
  if node.slots.any id then
    let kept := (node.slots.zip (listElements arguments)).filterMap fun (erased, e) =>
      if erased then none else some e.appArg!
    (scalars.zip kept).map fun (scalar, e) => decodeArgument scalar e
  else (scalars.zip (listElements (arguments.getArg! 3))).map fun (scalar, e) =>
    decodeArgument scalar e

/-- The application `f part ...` of the Lean function of `node` to the Lean values `parts` of its
parameters that are not erased, at a small `Int` `x` its value `x.val` (`LeanScalar.value`). -/
def Node.application (node : Node) (parts : List Expr) : Expr :=
  (mkAppN node.lean ((node.signature.scalars.toList.zip parts).map fun (scalar, x) =>
    scalar.value x).toArray).headBeta

/-- The `Computes` statement of `node` for the Lean values `parts` of its parameters:
`Computes program runtime function (List.map scalarValue [encode part, ...])
(scalarValue (encode (f part ...)))` (`Node.application`). -/
def computesStatement (program runtime : Expr) (node : Node) (parts : List Expr) : MetaM Expr := do
  let returned := mkApp (mkConst ``scalarValue)
    (node.signature.result.encode (node.application parts))
  return mkAppN (mkConst ``Computes)
    #[program, runtime, node.functionE, ← node.arguments parts, returned]

/-- The statement of the `Computes` theorem of `node`: `∀ e ... runtime a,
computesStatement program runtime node [a.1, ...]` over its erased parameters `e ...`. -/
def computesType (program : Expr) (node : Node) : MetaM Expr := do
  let scalars := node.signature.scalars.toList
  withLocalDeclD `runtime (mkConst ``Concrete.Runtime.Interface) fun runtime => do
  withLocalDeclD `a node.signature.inputType fun a => do
    let parts ← if scalars.isEmpty then pure #[]
      else Tactic.Header.tupleComponents a scalars.length
    mkForallFVars (node.erased ++ #[runtime, a])
      (← computesStatement program runtime node parts.toList)

/-- The premises of `computes_of_callsReturn` on the names and the parameter types of `node`: the
names of the parameters and the variables of its Clight function are distinct (`Nodup` by
`EndToEnd.nodup_of_natNodupCheck_map` at the numbers `Clight.Positive.toNat` of the names: the
kernel evaluates each name once and compares two numbers in one step, where deciding `Nodup`
itself compares two names bit by bit at each of the `n ^ 2 / 2` pairs, most of the kernel's time on
the 63 splits of `Std.Http.isKnownStatusCode`), and its parameters have by-value types
(`byValueType_of_all`, parameter by parameter with an erased or a small `Int` parameter, of an
object type, `byValueParametersProof`). -/
def Node.entryPremises (node : Node) : MetaM (Expr × Expr) := do
  let parameters := mkApp (mkConst ``Clight.Function.parameters) node.functionE
  let variables := mkApp (mkConst ``Clight.Function.variables) node.functionE
  let identType := mkConst ``Clight.Ident
  let names ← mkAppM ``List.map #[← mkAppOptM ``Prod.fst #[identType, mkConst ``Clight.CType],
    ← mkAppM ``HAppend.hAppend #[parameters, variables]]
  let namesProof := mkApp4 (mkConst ``EndToEnd.nodup_of_natNodupCheck_map [0]) identType
    (mkConst ``Clight.Positive.toNat) names
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  let byValue ← if node.slots.any id || node.signature.scalars.any (·.isTagged) then
      byValueParametersProof node.function.parameters
    else pure (mkApp2 (mkConst ``byValueType_of_all) parameters
      (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))
  return (namesProof, byValue)

/-- The entries of the parameters of `node` at the Lean values `parts` of the parameters that are
not erased (`Node.slotsOf`): `scalarValue (encode part)` with its Lean term, a small `Nat` as its
tagged word `Value.long (taggedWord x.val)` (the form that `taggedNat?` reads; `scalarValue
(.uint64 w)` is `.long w` by definition), and `erasedArgument` at an erased parameter. -/
def Node.parameterEntries (node : Node) (parts : List Expr) :
    List (Clight.Ident × Clight.CType × Entry) :=
  (node.function.parameters.zip (node.slotsOf parts)).map fun ((x, type), slot) =>
    match slot with
    | some (scalar, lean) =>
      let value := if scalar.isSignedNat then
          mkApp (mkConst ``Concrete.Value.long) (mkApp
            (mkConst ``Concrete.Runtime.taggedWord) (LeanScalar.signedNatValue (scalar.signedInput lean)))
        else if scalar.isSmallNat then
          mkApp (mkConst ``Concrete.Value.long) (mkApp
            (mkConst ``Concrete.Runtime.taggedWord) (LeanScalar.smallNatValue lean))
        else mkApp (mkConst ``scalarValue) (scalar.encode lean)
      (x, type, Entry.mk value (some (scalar, lean)) none none)
    | none => (x, type, Entry.mk erasedArgument none none none)

/-- `k` under the hypotheses `premises` on the runtime interface `runtime`, each a local
hypothesis of its name and of the type its builder gives from `runtime` and the hypotheses
`bound` before it (`computesTheoremAt`). -/
def withRuntimePremises (runtime : Expr) :
    List (Name × (Expr → Array Expr → MetaM Expr)) → Array Expr →
      (Array Expr → MetaM (Expr × Expr)) → MetaM (Expr × Expr)
  | [], bound, k => k bound
  | (name, typeOf) :: rest, bound, k => do
    withLocalDeclD name (← typeOf runtime bound) fun h =>
      withRuntimePremises runtime rest (bound.push h) k

/-- The context of the derivation for the body of `node` at the runtime interface `runtime`, for the
arguments with the Lean values `parts` and the returned value `returned`: with the conditions of the
Lean function on them (`leanConditions`) and with the cell of the body that the return equations of
all branches share (`RewrittenCell.start`). Both the theorem of a body (`computesTheoremAt`) and
that of a loop (`computesLoopTheoremAt`) take their context from here. -/
def Node.context (node : Node) (program runtime namesNodup : Expr)
    (callees : List (Clight.Ident × Node)) (headers : List HeaderNode)
    (externals : List ExternalNode) (boundRuntime : Bool) (parts : List Expr)
    (returned memory : Expr) (runtimeArgs : Array Expr := #[]) : MetaM Context := do
  let result := node.signature.result
  let conditions ← leanConditions (node.application parts)
  let rewritten ← if returned.isAppOfArity ``scalarValue 1 then
      some <$> RewrittenCell.start (decodeArgument result returned.appArg!)
    else pure none
  return {
    program, runtime, returned, memory, namesNodup, callees, headers, result, conditions, rewritten
    externals, boundRuntime, runtimeArgs
    model := mkApp2 (mkConst ``Concrete.clightModel) program runtime
    function := node.function
    functionE := node.functionE }

/-- The proof `leaf goal` of `goal`, whose variables have many constructors, without a split, when the kernel
accepts it: one derivation instead of one for each constructor. `none` when a branch depends on one of
them. -/
def wholeDerivation? (leaf : Expr → MetaM Expr) (goal : Expr) : MetaM (Option Expr) :=
  tryFresh (do
      let proof ← instantiateMVars (← leaf goal)
      let checked := mkApp (.lam `proof goal (.bvar 0) .default) proof
      return if (Kernel.check (← getEnv) (← getLCtx) checked).toOption.isSome then some proof else none)
    fun error => do
      if error.isInterrupt then throw error
      -- No record: the split comes next, and its error is the reason then.
      return none

/-- The statement and proof of the `Computes` theorem of `node`, `∀ runtime a,
computesStatement program runtime node [a.1, ...]`, from `callsReturn` on its body at each
constructor of its `Bool` and enumeration parameters, with the callees `callees` built before, the
header functions `headers` and the proof `namesNodup` that the definition names of the program
are distinct; with `runtime? := some runtime`, `∀ a, computesStatement program runtime node
[a.1, ...]` at that runtime interface, whose callees' theorems are at it too, and whose body may
call the external functions `externals` for their effects (`CallsReturn.external`). With
`runtime? := none`, the hypotheses `runtimePremises` (each a name and its type from the runtime
interface and the hypotheses before it) follow the runtime interface: `∀ runtime h₁ …, ∀ a, …`,
the callees' theorems take them after it, and the premises of the header nodes may be found
among them (`assumptionProof`). -/
def computesTheoremAt (program namesNodup : Expr) (node : Node)
    (callees : List (Clight.Ident × Node)) (headers : List HeaderNode)
    (externals : List ExternalNode := []) (runtime? : Option Expr := none)
    (runtimePremises : List (Name × (Expr → Array Expr → MetaM Expr)) := []) :
    MetaM (Expr × Expr) := do
  let scalars := node.signature.scalars.toList
  withLocalDeclD `runtime (mkConst ``Concrete.Runtime.Interface) fun runtimeVar => do
  let runtime := runtime?.getD runtimeVar
  withRuntimePremises runtimeVar (if runtime?.isSome then [] else runtimePremises) #[]
    fun runtimeArgs => do
  let bound := if runtime?.isSome then #[] else #[runtimeVar] ++ runtimeArgs
  let model := mkApp2 (mkConst ``Concrete.clightModel) program runtime
  let functionE := node.functionE
  let binders := (List.range scalars.length).zip scalars |>.map fun (i, scalar) =>
    (Name.mkSimple s!"x{i}", fun _ => pure scalar.leanType)
  let curried ← withLocalDeclsD binders.toArray fun ys => do
    let goal ← computesStatement program runtime node ys.toList
    let splits := (ys.toList.zip scalars).filterMap fun (y, scalar) =>
      scalar.cases?.map fun (casesOn, constructors) => (y, casesOn, constructors)
    let leaf (facts : List Expr) (goal : Expr) : MetaM Expr := do
      let arguments := goal.getArg! 3
      let returned := goal.getArg! 4
      let parts := node.decodeArguments arguments
      let parameters := mkApp (mkConst ``Clight.Function.parameters) functionE
      let (namesProof, byValue) ← node.entryPremises
      let lengthEq ← mkEqRefl (← mkAppM ``List.length #[parameters])
      let casted ← castedProof program runtime (node.slotsOf parts)
        (node.function.parameters.map (·.2))
      let valueType := mkApp (mkConst ``ClightSemantics.Model.Value) model
      withLocalDeclD `memory (mkApp (mkConst ``ClightSemantics.Model.Memory) model) fun memory => do
      let tempsType := mkApp (mkConst ``ClightSemantics.TempEnvironment) model
      withLocalDeclD `temps tempsType fun temps => do
        let context ← node.context program runtime namesNodup callees headers externals
          runtime?.isNone parts returned memory runtimeArgs
        let context ← if facts.isEmpty then pure context else context.assume facts
        let variables := node.parameterEntries parts
        -- A small `Int` parameter has an object type, which `parameterValue?` does not read:
        -- then the reader is `declaredParameterValue?` (`computes_of_callsReturn_reader`).
        let declared := scalars.any (·.isTagged)
        let var := mkAppN (mkConst (if declared then ``declaredParameterValue?
          else ``parameterValue?)) #[valueType, parameters, arguments]
        let derivation ← callsReturn context variables var [] temps node.function.body []
        let body ← mkLambdaFVars #[temps] derivation
        unless declared do
          return mkAppN (mkConst ``computes_of_callsReturn)
            #[program, runtime, functionE, arguments, returned, namesProof, byValue, lengthEq,
              casted, body]
        let reads ← withLocalDecl `x .implicit (mkConst ``Clight.Ident) fun x => do
          withLocalDecl `t .implicit (mkConst ``Clight.CType) fun t => do
          withLocalDecl `u .implicit valueType fun u => do
          withLocalDeclD `h (← mkEq (mkApp2 var x t) (← mkAppOptM ``Option.some #[valueType, u]))
              fun h => do
            mkLambdaFVars #[x, t, u, h] (mkAppN (mkConst ``member_of_declaredParameterValue?)
              #[model, parameters, arguments, x, t, u, h])
        return mkAppN (mkConst ``computes_of_callsReturn_reader)
          #[program, runtime, functionE, arguments, returned, var, namesProof, byValue,
            lengthEq, casted, reads, body]
    let goals := splits.foldl (fun (n : Nat) (_, _, constructors) => n * constructors.length) 1
    let whole? ← if goals ≤ 16 then pure none
      else wholeDerivation? (leaf (← splits.filterMapM byteFact?)) goal
    mkLambdaFVars ys (← whole?.getDM (casesProve (leaf []) goal splits))
  withLocalDeclD `a node.signature.inputType fun a => do
    let parts ← if scalars.isEmpty then pure #[]
      else Tactic.Header.tupleComponents a scalars.length
    let value ← mkLambdaFVars (node.erased ++ bound ++ #[a]) (mkAppN curried parts)
    let type ← mkForallFVars (node.erased ++ bound ++ #[a])
      (← computesStatement program runtime node parts.toList)
    return (type, value)

/-- The statement and proof of the `Computes` theorem of `node`, `∀ runtime a,
computesStatement program runtime node [a.1, ...]` for every runtime interface: `computesTheoremAt`
with no external functions and `runtime? := none`. -/
def computesTheorem (program namesNodup : Expr) (node : Node)
    (callees : List (Clight.Ident × Node)) (headers : List HeaderNode) : MetaM (Expr × Expr) :=
  computesTheoremAt program namesNodup node callees headers

/-- The scalar of an erased parameter, `Scalar.uint64 (taggedWord 0)`, whose Clight value
(`scalarValue`) is `erasedArgument`, `lean_box(0)`. -/
def erasedScalar : Expr :=
  mkApp (mkConst ``CertiLean.Runtime.Scalar.uint64)
    (mkApp (mkConst ``CompCert.V318.Concrete.Runtime.taggedWord) (mkNatLit 0))

/-- The statement and proof of the `Returns` theorem of `node` in the program `program` with its
Clight function `function` (the constants of the root): `∀ e ... x₀ ... xₙ, Returns program
function [encode x₀, ...] (encode (f x₀ ...))` over its erased parameters `e ...` and one variable
for each of its other parameters, with `erasedScalar` at each erased parameter (`Node.slotsOf`),
and `f` the Lean function of `node` (`Node.lean`). It is `EndToEnd.Returns.of_computes` on its
`Computes` theorem (`computesTheorem`) at the tuple of the variables, for every runtime
interface: the result is the scalar of the Lean function applied to the variables, not a value
that an interpreter computes. -/
def returnsTheorem (program function : Expr) (node : Node) : MetaM (Expr × Expr) := do
  let scalars := node.signature.scalars.toList
  let binders := (List.range scalars.length).zip scalars |>.map fun (i, scalar) =>
    (Name.mkSimple s!"x{i}", fun _ => pure scalar.leanType)
  withLocalDeclsD binders.toArray fun ys => do
    let arguments ← mkListLit (mkConst ``CertiLean.Runtime.Scalar)
      ((node.slotsOf ys.toList).map fun
        | some (scalar, x) => scalar.encode x
        | none => erasedScalar)
    let result := node.signature.result.encode (node.application ys.toList)
    let type := mkAppN (mkConst ``Returns) #[program, function, arguments, result]
    let levels := (← getConstInfo node.computes).levelParams.map Level.param
    let tuple ← tupleOf ys.toList
    let computes ← withLocalDeclD `runtime (mkConst ``Concrete.Runtime.Interface) fun runtime =>
      mkLambdaFVars #[runtime]
        (mkAppN (mkConst node.computes levels) (node.erased ++ #[runtime, tuple]))
    let value := mkAppN (mkConst ``Returns.of_computes) #[program, function, arguments, result,
      computes]
    return (← mkForallFVars (node.erased ++ ys) type, ← mkLambdaFVars (node.erased ++ ys) value)

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Rows.Inline.Literal
public meta import CertiLean.Contract.Rows.Inline.TieText
public meta import CertiLean.Simulation.Rows.Row
public meta import CertiLean.ToClight.Identifier
public meta import Lean

public import CertiLean.Contract.Rows.Inline.Calls
public import CertiLean.Contract.Rows.Inline.Literal
public import CertiLean.Contract.Rows.Inline.TaskSource
public import CertiLean.Contract.Rows.Inline.TieText
public import CertiLean.Simulation.Rows.Row
public import CertiLean.ToClight.Identifier

/-!
# Rows for externs whose C function is `static inline` in `lean.h`

A row links an `@[extern]` function to a theorem `Refines step tie code` about the body of its C
function (`CertiLean.Contract.Rows.Inline.Claim`). Three commands register rows:

* `@[inline_row f₁ … fₙ]` on a theorem `Refines step tie code`: the row of the externs `fᵢ`.
* `@[inline_family all source]` on a theorem `∀ i, Refines (step i) (tie i) (code i)`, with
  `all : List ι` and `source : ι → Lean.Name`: the row of `source i` for each member `i` of `all`.
* `inline_rows f in [f₁, …, fₙ] := proof`: the row of each extern `fᵢ`, by the theorem that `proof`
  proves with `fᵢ` for `f`.

The statement may have the premise `System.Platform.numBits = 64` of the 64-bit targets.

`addRow` checks that the theorem is a claim about the extern, from its statement and with the
kernel's reduction, and rejects

* a theorem with another conclusion,
* an extern whose C function is not the one of the code,
* a source step that is not the one of the extern (`isStepOf`), or that takes an instance or a table
  that the library does not declare for it (`isOwnInstance`, `sourceTables`),
* a code whose dropped arguments, parameter types or result type are not those of the C calls of the
  extern (`checkSignature`),
* a tie with a condition that a report cannot name (`tieText?`),
* an external function of the code without a contract, a call through another expression than a
  name, or a call of a name that a report cannot give (`Code.calls`),
* an extern that has a claim, from a row or from the standard extern with its C function.

It records the functions that the body reaches: the external ones, whose contracts the claim has, and
those that the code does not define, which no covered call reaches.
`inlineClaim? f` gives the claim of `f`: the statement and proof of its row, or, for another constant
with the C function of a standard extern (`Source.canonical`), those of `Refines.alias`.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Header.Inline

open Lean Meta Elab

/-- A row: the extern, its C function, and the theorem with the member of its family. -/
structure Row where
  /-- The `@[extern]` function. -/
  function : Name
  /-- Its C function. -/
  symbol : String
  /-- The theorem. -/
  claim : Name
  /-- The member of the family that the theorem is applied to, if it states a family. -/
  member? : Option Expr := none
  /-- The external functions that the body reaches (`Code.externals`). The claim has a contract of each
  one. -/
  externals : List String := []
  /-- The functions that the body names and no covered call reaches (`Code.undefined`). -/
  unreached : List String := []

/-- The registered rows. -/
initialize rowExtension : SimplePersistentEnvExtension Row (Array Row) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun rows => rows.foldl (· ++ ·) #[] }

/-- The kernel's weak head normal form of a closed term. -/
def kernelWhnf (e : Expr) : MetaM Expr := do
  ofExceptKernelException (Kernel.whnf (← getEnv) {} (← instantiateMVars e))

/-- The string that a closed term evaluates to. -/
def stringOf (e : Expr) : MetaM String := do
  match ← kernelWhnf e with
  | .lit (.strVal text) => return text
  | _ => throwError "{e} does not evaluate to a string literal"

/-- The elements of the list that a closed term evaluates to. -/
partial def elementsOf (e : Expr) : MetaM (List Expr) := do
  match (← kernelWhnf e).getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, head, tail]) => return head :: (← elementsOf tail)
  | _ => throwError "{e} does not evaluate to a list"

/-- The name that a closed term evaluates to. -/
partial def nameOf (e : Expr) : MetaM Name := do
  match (← kernelWhnf e).getAppFnArgs with
  | (``Name.anonymous, _) => return .anonymous
  | (``Name.str, #[pre, part]) => return .str (← nameOf pre) (← stringOf part)
  | (``Name.num, #[pre, part]) =>
    let .lit (.natVal part) ← kernelWhnf part | throwError "{e} does not evaluate to a name"
    return .num (← nameOf pre) part
  | _ => throwError "{e} does not evaluate to a name"

/-- The proof term of a row and its statement: the theorem, applied to the member. The tie of a
member of a family is the one that the family chooses for it (`headTie`). -/
def Row.proof (row : Row) : MetaM (Expr × Expr) := do
  let info ← getConstInfo row.claim
  let proof := mkConst row.claim (info.levelParams.map mkLevelParam)
  match row.member? with
  | none => return (proof, info.type)
  | some member =>
    let type ← instantiateForall info.type #[member]
    match type.getAppFnArgs with
    | (``Refines, #[step, tie, code]) =>
      return (mkApp proof member, mkApp3 (mkConst ``Refines) step (← headTie tie) code)
    | _ => return (mkApp proof member, type)

/-- The `Refines` or `RefinesLiteral` of the statement of a row: the statement itself, or its conclusion under the
premise `System.Platform.numBits = 64` of the 64-bit targets (`isPlatformPremise`). -/
def conclusion? (type : Expr) : Option Expr :=
  match type with
  | .forallE _ premise body _ =>
    if isPlatformPremise premise && !body.hasLooseBVars then conclusion? body else none
  | _ => if type.isAppOfArity ``Refines 3 || type.isAppOfArity ``RefinesLiteral 3 then some type else none

mutual

/-- Whether the instance `e` is made only of instances that are declared in the module of their
class. The classes of `Inline.Calls` and `Inline.Step` say which source values stand for the values
of a Lean type. An instance of another module could give a function the calls of another one. -/
partial def isOwnInstance (e : Expr) : MetaM Bool := do
  -- The instance search can leave `(fun a => i) a` in the instances under a binder.
  lambdaTelescope (← Core.betaReduce e).consumeMData fun _ e => do
    let .const name _ := e.getAppFn | return false
    let some className ← isClass? (← inferType e) | return false
    let env ← getEnv
    unless isInstanceCore env name &&
        env.getModuleIdxFor? name == env.getModuleIdxFor? className do return false
    hasOwnInstances e

/-- Whether every instance that the application `e` takes is one of these. -/
partial def hasOwnInstances (e : Expr) : MetaM Bool := do
  let parameters := (← getFunInfoNArgs e.getAppFn e.getAppNumArgs).paramInfo
  unless parameters.size == e.getAppNumArgs do return false
  (e.getAppArgs.zip parameters).allM fun (argument, parameter) =>
    if parameter.isInstImplicit then isOwnInstance argument else return true

end

/-- Whether `whole` is the calls of the extern `f` itself (`Step.calls`), by the library's own
instances. A family gives it by the member. -/
def isCallsOf (whole : Expr) (f : Name) : MetaM Bool := do
  let some calls ← whnfUntil whole ``Step.calls | return false
  let #[_, _, function] := calls.getAppArgs | return false
  return function.consumeMData.isConstOf f && (← hasOwnInstances calls)

/-- The tables of the source model that a row can have a step of: those of `RuntimeTable`, read off
the definition of `RuntimeTable.table`, and two that are not there, because the source model adds
their calls in layers of their own, below the one table that a certificate selects for a body
(`RuntimeTable.call_of_withExacts`):

* `ArrayOp.table`, the operations of arrays, strings and thunks (`Primitives.withArrayCalls`),
* `ExactOp.table`, the exact divisions. -/
def sourceTables : MetaM (List Name) := do
  let table := (← getConstInfoDefn ``Source.Model.RuntimeTable.table).value
  let listed ← (← getConstInfoInduct ``Source.Model.RuntimeTable).ctors.mapM fun kind => do
    let some name := (← whnfCore (table.beta #[mkConst kind])).consumeMData.constName?
      | throwError "the table of {.ofConstName kind} has no name"
    return name
  return ``Source.Model.ArrayOp.table :: ``Source.Model.ExactOp.table :: listed

/-- Whether `step` is the source step of the extern `f`:

* a primitive with the name `f`, or an operation with that name of a table of the source model,
* the task-manager branch of a task start, selected by its registered foreign operation,
* some of the calls of the function `f` (`Step.of`), all of them (`Step.unary`) or those with a
  proof (`Step.guarded`),
* a step that its statement gives to `f` (`Step.given`), when `f` is opaque: then Lean has no
  definition of `f` that the step could contradict. -/
def isStepOf (step : Expr) (f : Name) : MetaM Bool := do
  match step.getAppFnArgs with
  | (``Source.Model.Prim, #[name]) => return (← nameOf name) == f
  | (``Source.Model.CallTable.Step, #[operations, table, operation]) =>
    let some known := table.consumeMData.constName? | return false
    unless (← sourceTables).contains known do return false
    return (← nameOf (mkApp3 (mkConst ``Source.Model.CallTable.name) operations table operation)) == f
  | (``Task.Start.step, #[kind]) =>
    return (← nameOf (mkApp (mkConst ``Task.Start.source) kind)) == f
  | (``Step.of, #[whole, _, _]) => isCallsOf whole f
  | (``Step.given, #[name, _]) =>
    -- Read the original declaration kind. The exported view also hides definitions.
    let info ← withExporting (getConstInfo f) (isExporting := false)
    return (← nameOf name) == f && (info matches .opaqueInfo _)
  | (`CertiLean.Tactic.Header.Inline.Step.unary, arguments)
  | (`CertiLean.Tactic.Header.Inline.Step.guarded, arguments) =>
    -- These steps are defined in `Inline.Step`, which has rows and so imports this module.
    let some function := arguments.back? | return false
    return function.getAppFn.isConstOf f && (← hasOwnInstances step)
  | _ => return false

/-- The types of the parameters and of the result of the extern `f` in the compiler: those of its
declaration, or those of its Lean type when it has none, as a `noncomputable` extern. -/
def signatureOf (f : Name) : CoreM (List IR.IRType × IR.IRType) := do
  if let some decl := IR.findEnvDecl (← getEnv) f then
    return (decl.params.toList.map fun x => IR.Param.ty x, decl.resultType)
  let rec split (type : Expr) : CoreM (List IR.IRType × IR.IRType) := do
    match type with
    | .forallE _ domain range _ =>
      let (parameters, result) ← split range
      return (IR.toIRType (← Compiler.LCNF.toImpureType domain) :: parameters, result)
    | _ => return ([], IR.toIRType (← Compiler.LCNF.toImpureType type))
  split (← Compiler.LCNF.getOtherDeclMonoType f)

/-- C types at the extern boundary (`Lean.Expr.toCType` in the compiler).
A `void` or erased **result** is an object pointer. Only parameters of
these types are omitted, before comparing the argument types below. -/
def cTypeOf? : IR.IRType → Option Expr
  | .float => some (mkConst ``EmitC.ScalarClight.float64Type)
  | .float32 => some (mkConst ``EmitC.ScalarClight.float32Type)
  | .uint8 => some (mkConst ``EmitC.ScalarClight.uint8Type)
  | .uint16 => some (mkConst ``EmitC.ScalarClight.uint16Type)
  | .uint32 => some (mkConst ``EmitC.ScalarClight.uint32Type)
  | .uint64 | .usize => some (mkConst ``EmitC.ScalarClight.uint64Type)
  | .object | .tobject | .tagged | .void | .erased => some (mkConst ``objectPointer)
  | _ => none

/-- Check that the C function of `code` has the signature that the compiler calls for the extern
`f`: the code drops the arguments without a value at run time and no others, and the types of the
parameters and of the result are the C types of those of `f`. -/
def checkSignature (f : Name) (code : Expr) : MetaM Unit := do
  let (parameters, result) ← signatureOf f
  let dropped ← (← elementsOf (mkApp (mkConst ``Code.dropped) code)).mapM fun e =>
    return (← kernelWhnf e).isConstOf ``true
  let dropped := dropped ++ List.replicate (parameters.length - dropped.length) false
  unless dropped == parameters.map (fun type => type matches .erased | .void) do
    throwError "the claim drops other arguments than a call of {.ofConstName f}"
  let function := mkApp (mkConst ``Code.function) code
  let types ← (← elementsOf (mkApp (mkConst ``CompCert.V318.Clight.Function.parameters) function)).mapM
    fun parameter => mkAppM ``Prod.snd #[parameter]
  let returned := mkApp (mkConst ``CompCert.V318.Clight.Function.returnType) function
  let passed := parameters.filter fun type => !(type matches .erased | .void)
  let same (type : Expr) (expected : IR.IRType) : MetaM Bool := do
    let some expected := cTypeOf? expected | return false
    ofExceptKernelException (Kernel.isDefEq (← getEnv) {} type expected)
  unless types.length == passed.length && (← (types.zip passed).allM fun (t, e) => same t e) &&
      (← same returned result) do
    throwError "the C function of the claim has other types than a call of {.ofConstName f}"

/-- The functions that a body reaches, as `Code.calls` gives them, or why a report cannot name
them. -/
abbrev Calls : Type := Except String (List String × List String)

/-- The external functions that the body of `code` reaches, and the names that the code does not
define. An error when a call has another function expression than a name, when the claim has no
contract of one of the first, or when one of the second is not a name of the C source. -/
def Code.calls (code : Code) : Calls := do
  unless code.callsNames do throw "has a call that does not name its function"
  if let some name := code.externals.find? (!code.specifies ·) then
    throw s!"has no contract of the external function {name}"
  let undefined ← code.undefined.mapM fun name =>
    match Quote.sourceName? name with
    | some text => .ok text
    | none => .error "has a call of a function without a name in the C source"
  return (code.externals, undefined)

/-- The claim of an extern: its statement and proof, and the row that it comes from. -/
structure Found where
  /-- The row. -/
  row : Row
  /-- The statement, `Refines step tie code`, under the premise of the row if it has one. -/
  statement : Expr
  /-- Its proof. -/
  proof : Expr

/-- The claim that the extern `f` has from the row of the standard extern with its C function
(`Refines.alias`). It exists when that row is about the primitive step of the standard extern. -/
def inherited? (f : Name) : MetaM (Option Found) := do
  let env ← getEnv
  let standard := Source.canonical f
  if standard == f then return none
  let some symbol := getExternNameFor env `c f | return none
  for row in rowExtension.getState env do
    unless row.symbol == symbol && row.function == standard do continue
    let (proof, type) ← row.proof
    let (``Refines, #[step, tie, code]) := type.getAppFnArgs | continue
    unless step.isAppOfArity ``Source.Model.Prim 1 do continue
    let name := toExpr standard
    let same := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Name) name
    return some {
      row
      statement := mkApp3 (mkConst ``Refines) (mkApp (mkConst ``Source.Model.Prim) (toExpr f)) tie code
      proof := mkAppN (mkConst ``Refines.alias) #[tie, code, toExpr f, name, same, proof] }
  return none

/-- Add a row after the checks of the module docstring. -/
def addRow (row : Row) : MetaM Unit := do
  let (_, type) ← row.proof
  let some claim := conclusion? type
    | throwError "the conclusion of {.ofConstName row.claim} is not `Refines step tie code`"
  let #[step, tie, code] := claim.getAppArgs | unreachable!
  let symbol ← stringOf (mkApp (mkConst ``Code.symbol) code)
  unless getExternNameFor (← getEnv) `c row.function == some symbol do
    throwError "{.ofConstName row.function} is not implemented by the C function {symbol}"
  unless ← isStepOf step row.function do
    throwError "the source step of {.ofConstName row.claim} is not the one of \
      {.ofConstName row.function}"
  checkSignature row.function code
  -- A literal row has a fixed readback obligation established by global initialization.
  -- Its second argument is the string itself. Other rows carry a caller invariant.
  if claim.isAppOfArity ``Refines 3 && (tieText? (← getEnv) tie).isNone then
    throwError "the tie of {.ofConstName row.claim} has a condition that a report cannot name"
  -- Text for the report: the compiled code of `Code.calls` computes it.
  let (externals, unreached) ←
    match ← unsafe evalExpr Calls (mkConst ``Calls) (mkApp (mkConst ``Code.calls) code) with
    | .ok calls => pure calls
    | .error reason => throwError "{.ofConstName row.claim} {reason}"
  let rows := rowExtension.getState (← getEnv)
  if rows.any (·.function == row.function) then
    throwError "{.ofConstName row.function} has a row already"
  if let some found ← inherited? row.function then
    throwError "{.ofConstName row.function} has the claim of {.ofConstName found.row.function} already"
  if step.isAppOfArity ``Source.Model.Prim 1 then
    if let some other := rows.find? fun other =>
        other.symbol == symbol && Source.canonical other.function == row.function then
      throwError "{.ofConstName other.function} has a row, which the claim of \
        {.ofConstName row.function} would replace"
  modifyEnv fun env => rowExtension.addEntry env { row with symbol, externals, unreached }

/-- `@[inline_row f₁ … fₙ]` on a theorem `Refines step tie code` registers it for the externs `fᵢ`,
whose C function is the one of `code`. -/
syntax (name := inlineRow) "inline_row " ident+ : attr

/-- `@[inline_family all source]` on a theorem `∀ i, Refines (step i) (tie i) (code i)` registers it
at each member `i` of the list `all` for the extern `source i`, whose C function is the one of
`code i`. -/
syntax (name := inlineFamily) "inline_family " ident ident : attr

initialize registerBuiltinAttribute {
  name := `inlineRow
  descr := "register a theorem as the claim of externs whose C function is inline in lean.h"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do throwError "`inline_row` must be global"
    let `(attr| inline_row $functions:ident*) := stx | throwUnsupportedSyntax
    for function in functions do
      let function ← realizeGlobalConstNoOverloadWithInfo function
      (addRow { function, symbol := "", claim := decl }).run' {} {} }

initialize registerBuiltinAttribute {
  name := `inlineFamily
  descr := "register a family of theorems as the claims of externs whose C functions are inline \
    in lean.h"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do throwError "`inline_family` must be global"
    let `(attr| inline_family $all:ident $source:ident) := stx | throwUnsupportedSyntax
    let all ← realizeGlobalConstNoOverloadWithInfo all
    let source ← realizeGlobalConstNoOverloadWithInfo source
    (do
      for member in ← elementsOf (mkConst all) do
        let function ← nameOf (mkApp (mkConst source) member)
        addRow { function, symbol := "", claim := decl, member? := some member }).run' {} {} }

/-- `inline_rows f in [f₁, …, fₙ] := proof` adds one theorem and one row for each extern `fᵢ`: the
theorem `Rows.fᵢ`, whose proof is `proof` with `fᵢ` for `f` and whose statement is the type of that
proof, a claim `Refines step tie code`. -/
elab doc?:(docComment)? "inline_rows " x:ident " in " "[" functions:ident,* "]" " := " proof:term :
    command => do
  for function in functions.getElems do
    let instantiated ← proof.raw.replaceM fun stx => do
      return if stx.isIdent && stx.getId == x.getId then some function.raw else none
    Elab.Command.liftTermElabM do
      let name ← realizeGlobalConstNoOverloadWithInfo function
      let claim := (← getCurrNamespace) ++ `Rows ++ privateToUserName name
      let value ← Elab.Term.withDeclName claim do
        let value ← Elab.Term.elabTermAndSynthesize instantiated none
        instantiateMVars value
      let type ← instantiateMVars (← inferType value)
      addDecl (.thmDecl { name := claim, levelParams := [], type, value })
      let text ← match doc? with
        | some doc => getDocStringText doc
        | none => pure s!"The body of the C function of `{privateToUserName name}` implements it."
      addDocStringCore claim text
      addRow { function := name, symbol := "", claim }

/-- The claim of the extern `f`: the one of the standard extern with its C function (`inherited?`),
or that of its row, stated at the step of `f`. `none` when there is no row. A function with both has
them from two modules that do not import each other. The first one is about every source step of the
primitive, so the row cannot narrow it. -/
def inlineClaim? (f : Name) : MetaM (Option Found) := do
  if let some found ← inherited? f then return some found
  let some row := (rowExtension.getState (← getEnv)).find? (·.function == f) | return none
  let (proof, type) ← row.proof
  match type.getAppFnArgs with
  | (``Refines, #[step, tie, code]) =>
    let step := if step.isAppOfArity ``Source.Model.Prim 1 then mkApp step.appFn! (toExpr f) else step
    return some { row, statement := mkApp3 (mkConst ``Refines) step tie code, proof }
  | _ => return some { row, statement := type, proof }

end CertiLean.Tactic.Header.Inline

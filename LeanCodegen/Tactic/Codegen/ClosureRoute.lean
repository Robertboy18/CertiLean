/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Tactic.Codegen.CallRoute
import LeanCodegen.Tactic.Header.ClaimApplication
import LeanCodegen.Runtime.Header.Inline.CallSiteFixed
import LeanCodegen.Runtime.Header.Inline.CodePointer

/-!
# The closure route of `certify`

A root whose lowered body allocates a closure on the code pointer of an internal function
(`lean_alloc_closure((void*)(code), n, k)` with `k < n` fixed arguments), stores the fixed
arguments (`lean_closure_set`), hands the closure to an internal function of the C file and
returns that function's result, each through the copies of the lowering into local variables
(`shape?`), has no node on the call route: the call of `lean_alloc_closure` has no header row.
The closure route builds the root's `Computes` theorem at
`ClosureApplicationRuntimeLayer.extend program (dispatcher program)`, or at the tower of
application layers on the dispatcher (`ClosureApplicationRuntimeLayer.tower`) when the code of the
closure reaches roots of the same shape (`nesting`), from the actual lowered bodies at the
concrete values they compute, each in its numeral form (`literalOf`):

* the root's frame reads the code pointer by `withCodePointers` (`reads_withCodePointers`); before
  the allocation, calls and assignments are tracked from the memory of the frame
  (`CallsReturnOwned.callFromAt`, `assignedLocal`); the allocation is
  `CallsReturnOwned.allocationAt` (the closure object of count 1) with no fixed argument and
  otherwise `allocationFromAt`, the stores `closureSetAt` and the last store
  `ofClosureConstruction`; the call of the receiver is `CallsReturnOwned.passClosureAt`
  (`rootComputes`);
* an assignment of a local variable is `CallsReturnOwned.assign` or `assignDeclared` at the premise
  `InvariantStates.assign`: the locals of a frame are not the closure block
  (`local_ne_nextBlock_of_functionEntry` at the root, `local_ne_of_le_nextBlock` after calls, the
  fresh locals of the receiver), so the closure object stays (`closureObject_keepAssign`,
  `closureConstruction_keepAssign`);
* the receiver's body is a `CallsReturnOwned` derivation at the closure object of the tracked
  count (`ownedFrom`): `lean_inc_ref` (`incRefAt`), `lean_apply_1` by the shared rule while the
  count is above 1 (`applySharedAt`, with fixed arguments or at a quiet runtime
  `applySharedFixedAt`) and by the exclusive rule at 1 (`applyExclusiveAt`,
  `applyExclusiveFixedAt`), calls of internal functions (`callAt`), branches decided by the
  values (`ifThenElseAt`, the other branch from no state) and the return (`tailAt`);
* the code that `lean_apply_1` runs is a `CallsReturn` derivation at the quiet runtime of the base
  of the layer (the external calls with the empty trace, `Concrete.Runtime.Interface.quiet`) on
  the fixed arguments and the argument it gets (`plainComputes`), a call of a root of the same
  shape is its `Computes` theorem at that quiet runtime (`calleeComputes`), whose calls of `lean_box` and `lean_unbox` are
  `Header.Bool.computes_box` and `Header.Unbox.computes_unbox` and whose other calls of internal
  functions are derivations of the same kind; a switch runs the cases that its argument selects
  (`selectedCases`) and a `goto` the statements from its label (`labeled?`, as `findLabel`);
* in the code of a closure and in the internal functions that the root, a receiver or that code
  call (`plainFrom`), the calls of `lean_is_scalar` and `lean_dec` on tagged words are
  `CallsReturn.external` (`quietExternal`) at the runtime of the derivation: the dispatcher with
  application layers on it or its quiet runtime.

The level-(3) claim is `Header.totalCorrect_of_computes_applyCalleesCheck` (`closureTotal`), or
its `_tower` form, at the externals `Header.closureAllowed` and the big-number functions that the
functions call (`closureBignums`). The route takes closures with one argument missing (arity one
more than the fixed arguments), those that `lean_apply_1` runs; a release of the closure on a
taken branch is rejected (the route has no runtime layer for the release).
-/

namespace LeanCodegen.Tactic.Codegen.ClosureRoute

open Lean Meta Elab
open Lean.Elab.Term (TermElabM)
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd
open LeanCodegen.Tactic
open LeanCodegen.Runtime.Header.Inline

/-! ## S1: the shape of the root -/

/-- The statements of a body in order, through sequences, labels and skips. -/
partial def flatten : Clight.Statement → List Clight.Statement
  | .sequence first second => flatten first ++ flatten second
  | .label _ body => flatten body
  | .skip => []
  | statement => [statement]

/-- The natural number of a constant expression, through casts. -/
partial def constant? : Clight.Expr → Option Nat
  | .constInt bits _ => some bits.toNat
  | .constLong bits _ => some bits.toNat
  | .cast value _ => constant? value
  | _ => none

/-- The global whose code pointer an expression reads, through casts. -/
partial def codeGlobal? : Clight.Expr → Option Clight.Ident
  | .variable x (.function ..) => some x
  | .cast value _ => codeGlobal? value
  | _ => none

/-- The place an expression reads, through casts: a temporary (`true`) or a local variable that
is not a function (`false`). -/
partial def place? : Clight.Expr → Option (Bool × Clight.Ident)
  | .tempVariable x _ => some (true, x)
  | .variable _ (.function ..) => none
  | .variable x _ => some (false, x)
  | .cast value _ => place? value
  | _ => none

/-- The place that holds the value of `place` after the copies at the head of `statements`
(assignments of a local variable from the place that holds the value), and the statements after
them. -/
partial def copies (place : Bool × Clight.Ident) :
    List Clight.Statement → (Bool × Clight.Ident) × List Clight.Statement
  | statements@(.assign (.variable x _) value :: rest) =>
    if place? value == some place then copies (false, x) rest else (place, statements)
  | statements => (place, statements)

/-- A root of the closure route: the code function `code` of the closure, its arity, its number
`numFixed` of fixed arguments, and the internal function `receiver` that the root calls on the
closure. -/
structure Shape where
  code : Clight.Ident
  arity : Nat
  numFixed : Nat
  receiver : Clight.Ident

/-- Whether `statement` is a call of `lean_alloc_closure` with a result on three arguments. -/
def isAllocation : Clight.Statement → Bool
  | .call (some _) (.variable alloc _) [_, _, _] => identifierText alloc == "lean_alloc_closure"
  | _ => false

/-- The shape of the lowered body `body` in the definitions `definitions` of the lowered file:
statements, `lean_alloc_closure((void*)(code), n, k)` into a temporary, with `code` an internal
function of the C file and `k < n`, the copies of the closure into local variables, statements
(the `lean_closure_set` stores of the `k` fixed arguments), the first call of an internal
function of the C file on the place that holds the closure into a temporary, its copies, and the
return of the place that holds its result. -/
def shape? (definitions : List (Clight.Ident × Clight.GlobDef)) (body : Clight.Statement) :
    Option Shape := do
  let statements := flatten body
  let index ← statements.findIdx? isAllocation
  let .call (some closure) _ [codeArgument, arityArgument, fixedArgument] :: rest :=
      statements.drop index | none
  let code ← codeGlobal? codeArgument
  let arity ← constant? arityArgument
  let numFixed ← constant? fixedArgument
  guard (numFixed < arity)
  let (closurePlace, rest) := copies (true, closure) rest
  let receives : Clight.Statement → Bool
    | .call (some _) _ arguments => arguments.any (place? · == some closurePlace)
    | _ => false
  let receiverIndex ← rest.findIdx? receives
  let .call (some result) (.variable receiver _) _ :: rest := rest.drop receiverIndex | none
  let (resultPlace, rest) := copies (true, result) rest
  let [.return (some returned)] := rest | none
  guard (place? returned == some resultPlace)
  let some (.function (.internal _)) := definitions.lookup code | none
  let some (.function (.internal _)) := definitions.lookup receiver | none
  return { code, arity, numFixed, receiver }

/-- The number of roots of the closure route (`shape?`) nested in the internal function
`identifier` of `definitions`, through the code of the closure of a root and the internal calls,
within `fuel` steps: the number of application layers (`ClosureApplicationRuntimeLayer.extend`)
over the dispatcher at which a root runs, one for its closure and one for each closure that the
code of its closure allocates in turn. -/
def nesting (definitions : List (Clight.Ident × Clight.GlobDef)) :
    Nat → Clight.Ident → Nat
  | 0, _ => 0
  | fuel + 1, identifier =>
    match definitions.lookup identifier with
    | some (.function (.internal function)) =>
      match shape? definitions function.body with
      | some shape => nesting definitions fuel shape.code + 1
      | none => function.body.calleeIdentifiers.foldl
          (fun deepest callee => max deepest (nesting definitions fuel callee)) 0
    | _ => 0

/-! ## The values of the derivations -/

/-- The globals of the derivations of one root: the evaluation, the input and program, the
distinct definition names of the program, and the identifiers of the initialization slice of the
header (`RuntimeHeaderClight.identifiers`), whose `lean_box` the code calls. -/
structure Walk where
  evaluation : Evaluation
  input : Expr
  program : Expr
  namesNodup : Expr
  boxIds : Expr

/-- The numeral form of a closed value `value`: `Value.int` or `Value.long` of the numeral of its
word when the kernel reduces the word to a literal and checks the two values equal
(`Kernel.whnf`, `Kernel.isDefEq`); otherwise `value`. The values of a derivation are computed one
from another (a cast of the unboxed result of a call of the boxed result of a call, ...), and
without this form the term of each nests the terms of all before it: on the goal
`Bool.eq_false_or_eq_true` the reduction of the condition of the receiver's branch stops at the
default `maxRecDepth`. -/
def literalOf (value : Expr) : MetaM Expr := do
  if value.hasFVar || value.hasMVar then return value
  let env ← getEnv
  let lctx ← getLCtx
  let .ok head := Kernel.whnf env lctx value | return value
  let numeral (constructor word : Name) (ofNat : Nat → Expr) : Option Expr := do
    guard (head.isAppOfArity constructor 1)
    let .ok (.lit (.natVal n)) := Kernel.whnf env lctx (mkApp (mkConst word) head.appArg!)
      | none
    let literal := mkApp (mkConst constructor) (ofNat n)
    guard ((Kernel.isDefEq env lctx value literal).toOption == some true)
    return literal
  if let some literal := numeral ``Concrete.Value.int ``UInt32.toNat
      fun n => toExpr (UInt32.ofNat n) then return literal
  if let some literal := numeral ``Concrete.Value.long ``UInt64.toNat
      fun n => toExpr (UInt64.ofNat n) then return literal
  return value

/-- The value of the expression `e` from the reader `var` and the temporaries `temps`, as
`evalExpr?` computes it at every memory: a variable is read by `var`, at its type. Each value is
in its numeral form (`literalOf`). -/
partial def evalE (context : Calls.Context) (var : Expr) (temps : List (Clight.Ident × Calls.Entry))
    (e : Clight.Expr) : MetaM Calls.Entry := do
  let typeOf (e : Clight.Expr) := Calls.quote e.typeOf
  match e with
  | .constInt bits _ =>
    return { value := mkApp (mkConst ``Concrete.Value.int) (toExpr bits), literal? := some bits }
  | .constLong bits _ =>
    return { value := mkApp (mkConst ``Concrete.Value.long) (toExpr bits), long? := some bits }
  | .variable x type =>
    let value ← Calls.someValue context (mkApp2 var (Calls.quote x) (Calls.quote type))
      m!"the variable {repr x}"
    return { value := ← literalOf value }
  | .tempVariable x _ =>
    let some (_, entry) := temps.find? (·.1 == x)
      | throwError "the temporary {repr x} is read before it is set"
    return entry
  | .unary operation value _ =>
    let v ← evalE context var temps value
    let option := mkAppN (mkConst ``ClightSemantics.Model.unary)
      #[context.model, toExpr operation, v.value, typeOf value, context.memory]
    return { value := ← literalOf (← Calls.someValue context option m!"a unary operation") }
  | .binary operation left right _ =>
    let a ← evalE context var temps left
    let b ← evalE context var temps right
    let option := mkAppN (mkConst ``ClightSemantics.Model.binary)
      #[context.model, toExpr operation, a.value, typeOf left, b.value, typeOf right,
        context.memory]
    return { value := ← literalOf (← Calls.someValue context option m!"a binary operation") }
  | .cast value type =>
    let v ← evalE context var temps value
    let option := mkAppN (mkConst ``ClightSemantics.Model.cast)
      #[context.model, v.value, typeOf value, Calls.quote type, context.memory]
    return { value := ← literalOf (← Calls.someValue context option m!"a cast") }
  | _ => throwError "the expression is not a constant, a variable, a temporary, an operation or \
      a cast"

/-- The entries of the arguments `args`. -/
def entries (context : Calls.Context) (var : Expr) (temps : List (Clight.Ident × Calls.Entry))
    (args : List Clight.Expr) : MetaM (List (Clight.Expr × Calls.Entry)) :=
  args.mapM fun argument => return (argument, ← evalE context var temps argument)

/-- The proof of `ParametersCasted model parameters values` at values that each cast leaves
unchanged at every memory, by `Eq.refl` conjunct by conjunct. -/
partial def castedRefl (proposition : Expr) : MetaM Expr := do
  let proposition ← whnf proposition
  if proposition.isConstOf ``True then return mkConst ``True.intro
  let some (head, rest) := proposition.and?
    | throwError "unexpected casted premise {← ppExpr proposition}"
  let headProof ← forallTelescope (← whnf head) fun xs body => do
    let some (_, _, right) := body.eq? | throwError "unexpected casted premise"
    mkLambdaFVars xs (← mkEqRefl right)
  return mkApp4 (mkConst ``And.intro) head rest headProof (← castedRefl rest)

/-- The premise `((function.parameters ++ function.variables).map Prod.fst).Nodup` of the
function `functionE`, by `nodup_of_natNodupCheck_map`. -/
def namesProof (functionE : Expr) : MetaM Expr := do
  let identType := mkConst ``Clight.Ident
  let names ← mkAppM ``List.map #[← mkAppOptM ``Prod.fst #[identType, mkConst ``Clight.CType],
    ← mkAppM ``HAppend.hAppend #[mkApp (mkConst ``Clight.Function.parameters) functionE,
      mkApp (mkConst ``Clight.Function.variables) functionE]]
  return mkApp4 (mkConst ``EndToEnd.nodup_of_natNodupCheck_map [0]) identType
    (mkConst ``Clight.Positive.toNat) names
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))

/-- The context of a derivation of `function` at `runtime`, with the local memory `memory`. -/
def contextOf (walk : Walk) (runtime : Expr) (function : Clight.Function)
    (functionE memory : Expr) :
    Calls.Context :=
  { program := walk.program, runtime
    model := mkApp2 (mkConst ``Concrete.clightModel) walk.program runtime
    function, functionE, returned := mkConst ``Unit.unit, memory
    namesNodup := walk.namesNodup, callees := [], headers := [], result := .bool }

/-- The cast of the entry `entry` from `source` to `target` (`Calls.castProof`) in its numeral
form (`literalOf`), with the premise `∀ memory, model.cast value source target memory = some cast`
at that form. -/
def castOf (context : Calls.Context) (entry : Calls.Entry) (source target : Clight.CType) :
    MetaM (Expr × Expr) := do
  let (cast, hcast) ← Calls.castProof context entry source target
  let literal ← literalOf cast.value
  if literal == cast.value then return (cast.value, hcast)
  return (literal, ← Calls.everyMemory context context.valueType literal)

/-- The return of `value` (the statement `statementE`) at the reader `var` and the temporaries
`tempsE`: the returned value cast to the return type and the proof of
`∀ memory, execStmt? model var returnType memory statement temps = some (.returned w)`. -/
def returnProof (context : Calls.Context) (var : Expr) (temps : List (Clight.Ident × Calls.Entry))
    (tempsE statementE : Expr) (value : Clight.Expr) : MetaM (Expr × Expr) := do
  let entry ← evalE context var temps value
  let hvalue ← Calls.everyMemory context context.valueType entry.value
  let returnType := context.function.returnType
  let (cast, hcast) ← castOf context entry value.typeOf returnType
  return (cast, mkAppN (mkConst ``execStmt?_return_of_cast)
    #[context.model, var, Calls.quote returnType, tempsE, (statementE.getArg! 0).getArg! 1,
      entry.value, cast, hvalue, hcast])

/-- The truth value of the condition `condition` at every memory: its value, the decision and
the premises `hcondition` and `hbool`. -/
def decisionOf (context : Calls.Context) (var : Expr) (temps : List (Clight.Ident × Calls.Entry))
    (condition : Clight.Expr) : MetaM (Expr × Bool × Expr × Expr) := do
  let entry ← evalE context var temps condition
  let option := mkAppN (mkConst ``ClightSemantics.Model.boolValue)
    #[context.model, entry.value, Calls.quote condition.typeOf, context.memory]
  let decision ← whnf (← Calls.someValue context option m!"the truth value of a condition")
  let value ← match decision with
    | .const ``Bool.true _ => pure true
    | .const ``Bool.false _ => pure false
    | _ => throwError "the condition of a branch is not decided by the values: \
        {← ppExpr decision}"
  return (entry.value, value, ← Calls.everyMemory context context.valueType entry.value,
    ← Calls.everyMemory context (mkConst ``Bool) decision)

/-- The integer of a closed term of `Int` that the kernel reduces to `Int.ofNat` or `Int.negSucc`
of a numeral (`Kernel.whnf`), as `literalOf` reads a word. -/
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

/-- The switch argument of the discriminant `discriminant` at every memory: its value, the integer
that `switchArgument` gives on it, and the premises `hdiscriminant` and `hargument` of
`CallsReturn.switch`. -/
def switchArgumentOf (context : Calls.Context) (var : Expr)
    (temps : List (Clight.Ident × Calls.Entry)) (discriminant : Clight.Expr) :
    MetaM (Expr × Int × Expr × Expr) := do
  let entry ← evalE context var temps discriminant
  let option := mkAppN (mkConst ``ClightSemantics.Model.switchArgument)
    #[context.model, entry.value, Calls.quote discriminant.typeOf]
  let some argument ← integerOf? (← Calls.someValue context option m!"the switch argument")
    | throwError "the switch argument is not an integer that the kernel computes"
  let hargument ← mkEqRefl (← mkAppOptM ``Option.some #[mkConst ``Int, toExpr argument])
  return (entry.value, argument, ← Calls.everyMemory context context.valueType entry.value,
    hargument)

/-- The number of the labeled statements `cases`. -/
def casesLength : Clight.LabeledStatements → Nat
  | .nil => 0
  | .cons _ _ tail => casesLength tail + 1

/-- `sequenceOfLabeledStatements cases` and its term, built from the subterms of the term `casesE`
of `cases`. -/
def sequenceOfCases : Clight.LabeledStatements → Expr → Clight.Statement × Expr
  | .nil, _ => (.skip, Calls.quote Clight.Statement.skip)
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

/-- The definition at `identifier` of the program of the input of `walk`, the definition whose
membership `Calls.dispatcherMember?` proves: that of the lowered file of the evaluation of `walk`,
otherwise that of the inline-closure header, and `none` when neither defines `identifier`. The
checks of a call that read the callee's definition only (whether it is external, the callee of an
internal call) look it up here, without the term of the membership proof, which quotes the whole
definition. -/
def definitionAt? (walk : Walk) (identifier : Clight.Ident) : Option Clight.GlobDef :=
  match walk.evaluation.lowered.definitions.lookup identifier with
  | some definition => some definition
  | none => Calls.inlineHeaderDefinitions.lookup identifier

/-- The callee of a call of `identifier`, an internal function of the program. -/
def internalCallee (walk : Walk) (identifier : Clight.Ident) : MetaM Clight.Function := do
  let some (.function (.internal callee)) := definitionAt? walk identifier
    | throwError "the call of {identifierText identifier} is not a call of an internal function \
        of the program"
  return callee

/-- The parts of the assignment of `value` to the local variable `x` of the type `type`: the proof
of `(x, type) ∈ function.parameters ++ function.variables`, the by-value proof of an object
pointer (`ByValueType.pointer`, for `assignDeclared`; `none` for a scalar, for `assign`), the
value of `value`, the value after its cast to `type`, and the premises `hvalue` and `hcast` at
every memory. -/
def assignOf (context : Calls.Context) (var : Expr) (temps : List (Clight.Ident × Calls.Entry))
    (x : Clight.Ident) (type : Clight.CType) (value : Clight.Expr) :
    MetaM (Expr × Option Expr × Expr × Expr × Expr × Expr) := do
  let locals := context.function.parameters ++ context.function.variables
  let some position := locals.findIdx? fun (y, t) =>
      y == x && LeanCodegen.CompCert.V318.Concrete.Runtime.clightTypeBEq t type
    | throwError "the assignment is not to a local variable of its type"
  let pointer? := match type with
    | .pointer .. => Calls.byValueTypeProof? type
    | _ => none
  unless scalarTypeBEq type type || pointer?.isSome do
    throwError "the assigned variable is not of a scalar or a pointer type"
  let pairType ← mkAppM ``Prod #[mkConst ``Clight.Ident, mkConst ``Clight.CType]
  let hlocal ← Calls.memProof pairType (locals.map Calls.quote) position
  let entry ← evalE context var temps value
  let hvalue ← Calls.everyMemory context context.valueType entry.value
  let (cast, hcast) ← castOf context entry value.typeOf type
  return (hlocal, pointer?, entry.value, cast, hvalue, hcast)

/-- The reader after the assignment of `v` to `x` of the type `type`: `setDeclaredVariable` for an
object pointer, `setVariable` for a scalar. -/
def assignedReader (context : Calls.Context) (var : Expr) (pointer : Bool) (x : Clight.Ident)
    (type : Clight.CType) (v : Expr) : Expr :=
  mkAppN (mkConst (if pointer then ``setDeclaredVariable else ``setVariable))
    #[context.valueType, var, Calls.quote x, Calls.quote type, v]

/-- `Eq.refl true`, the premise `scalarTypeBEq t t = true` of a scalar assignment. -/
def trueRefl : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- The argument types, result type and convention of the type of a called function. -/
def signatureOf (calleeType : Expr) : MetaM (Expr × Expr × Expr) := do
  unless calleeType.isAppOfArity ``Clight.CType.function 3 do
    throwError "the called expression does not have a function type"
  return (calleeType.getArg! 0, calleeType.getArg! 1, calleeType.getArg! 2)

/-! ## S2: the states of the closure and the layers of its runtime -/

/-- The state of the closure in an owned derivation: before its allocation (the memory is
`start`; `le`, when present, the proof that the frontier of the memory at the entry of the body is
at most that of `start`, which is that memory when absent), under construction from the memory
`start` with `numFixed` fixed arguments of which `values` are stored (`ClosureConstruction`), the
closure object of a count with the fixed arguments `values` (`ClosureObject`), or handed over (no
memory fact). -/
inductive State where
  | start (start : Expr) (le : Option Expr)
  | construction (start : Expr) (numFixed : Nat) (values : List Expr)
  | object (count : Nat) (values : List Expr)
  | none

/-- The facts of an owned derivation of one root: the base `base` of its runtime
`extend program base` (or of the quiet runtime of that layer, at which the code of a closure
runs), the runtime, the closure block, the code pointer and the code function of the closure, the
proof `lookup` of `(clightModel program base).findFunction code = some (.internal code)`, and its
arity. -/
structure Closure where
  base : Expr
  runtime : Expr
  block : Expr
  code : Expr
  codeFunction : Clight.Function
  codeFunctionE : Expr
  lookup : Expr
  arity : Nat

/-- The list term of the values `values`. -/
def valuesList (values : List Expr) : MetaM Expr :=
  mkListLit (mkConst ``Concrete.Value) values

/-- The proof that the frontier of the memory at the entry of the body is at most that of `start`
in the state `.start start le`: `le`, or `Nat.le_refl` when `start` is that memory. -/
def startLe (start : Expr) (le : Option Expr) : Expr :=
  le.getD (mkApp (mkConst ``Nat.le_refl) (mkApp (mkConst ``Clight.Positive.toNat)
    (mkApp (mkConst ``Concrete.Memory.State.nextBlock) start)))

/-- The memory fact of the state `state`. -/
def Closure.fact (closure : Closure) : State → MetaM Expr
  | .start start _ => do
    withLocalDeclD `memory (mkConst ``Concrete.Memory.State) fun memory => do
      mkLambdaFVars #[memory] (← mkEq memory start)
  | .construction start numFixed values => do
    let valuesE ← valuesList values
    withLocalDeclD `memory (mkConst ``Concrete.Memory.State) fun memory => do
      mkLambdaFVars #[memory] (mkAppN (mkConst ``Concrete.Runtime.ClosureConstruction)
        #[start, closure.code, mkNatLit closure.arity, mkNatLit numFixed, valuesE, memory])
  | .object count values => do
    let valuesE ← valuesList values
    withLocalDeclD `memory (mkConst ``Concrete.Memory.State) fun memory => do
      mkLambdaFVars #[memory] (mkAppN (mkConst ``Concrete.Runtime.ClosureObject)
        #[memory, closure.block, toExpr (UInt32.ofNat count), closure.code,
          mkNatLit closure.arity, valuesE])
  | .none => do
    withLocalDeclD `memory (mkConst ``Concrete.Memory.State) fun memory => do
      mkLambdaFVars #[memory] (mkConst ``True)

/-- The premise `stable` of `CallsReturnOwned.callAt` at the memory fact `fact` of `state`. -/
def Closure.stable (closure : Closure) (state : State) (fact : Expr) : MetaM Expr := do
  let stateType := mkConst ``Concrete.Memory.State
  withLocalDeclD `memory stateType fun memory => do
  withLocalDeclD `later stateType fun later => do
  withLocalDeclD `hP (fact.beta #[memory]) fun hP => do
  withLocalDeclD `preservation (← mkAppM ``Concrete.Memory.State.PreservesExistingBlocks
      #[memory, later]) fun preservation => do
    let value ← match state with
      | .object count values => do
        pure (mkAppN (mkConst ``Concrete.Runtime.ClosureObject.preserved)
          #[memory, closure.block, toExpr (UInt32.ofNat count), closure.code,
            mkNatLit closure.arity, ← valuesList values, hP, later, preservation])
      | .none => pure (mkConst ``True.intro)
      | _ => throwError "a call of an internal function before the closure is an object"
    mkLambdaFVars #[memory, later, hP, preservation] value

/-- The block and the offset of the code pointer of the closure. -/
def codePointer (closure : Closure) : MetaM (Expr × Expr) := do
  let code ← whnf closure.code
  unless code.isAppOfArity ``Concrete.Value.pointer 2 do
    throwError "the code of the closure is not a pointer"
  return (code.getArg! 0, code.getArg! 1)

/-- Whether one of the values `values` (a list term) is a pointer to the closure block. -/
def passesClosure (closure : Closure) (values : Expr) : MetaM Bool := do
  for value in Calls.listElements values do
    let value ← whnf value
    if value.isAppOfArity ``Concrete.Value.pointer 2 then
      if ← isDefEq (value.getArg! 0) closure.block then return true
  return false

/-- The context of an owned derivation: the walk, the closure, the function, the local
environment `locals`, the owned blocks `owned`, the proof that the closure block is owned, the
proof `distinct` of `∀ {y b s}, locals y = some (b, s) → b ≠ closure.block`, and the proof `entry`
of the `FunctionEntry1` of the frame of a root (none in the frame of a receiver). -/
structure Owned where
  walk : Walk
  closure : Closure
  context : Calls.Context
  locals : Expr
  owned : Expr
  inside : Expr
  distinct : Expr
  entry : Option Expr

/-- The base `base` of the runtime `extend program base` of a root, or of its quiet runtime
`(extend program base).quiet`, at which the code of a closure runs. -/
def closureBase? (runtime : Expr) : Option Expr :=
  let layer := if runtime.isAppOfArity ``Concrete.Runtime.Interface.quiet 1 then runtime.appArg!
    else runtime
  if layer.isAppOfArity ``Concrete.Runtime.ClosureApplicationRuntimeLayer.extend 2 then
    some layer.appArg!
  else none

/-- The proof that `runtime` has the rules of one layer: `dispatcherIncludes` at the dispatcher,
the proof at `base` with the application rules added (`lift`) at `extend program base`, and the
proof at a runtime (`quiet`) at its quiet runtime: the closure layer
(`ClosureRuntimeLayer.Includes`) and the reference-count layer (`RefCountRuntimeLayer.Includes`)
at the runtime of a root and of the code of a closure. -/
partial def includesAt (lift quiet : Name) (dispatcherIncludes program runtime : Expr) :
    MetaM Expr := do
  if runtime.isAppOfArity ``Concrete.Runtime.Interface.quiet 1 then
    return ← mkAppM quiet #[← includesAt lift quiet dispatcherIncludes program runtime.appArg!]
  if runtime.isAppOfArity ``Concrete.Runtime.ClosureApplicationRuntimeLayer.extend 2 then
    let base := runtime.appArg!
    return ← mkAppM lift #[← includesAt lift quiet dispatcherIncludes program base,
      mkApp2 (mkConst ``Concrete.Runtime.ClosureApplicationRuntimeLayer.Call) program base]
  return dispatcherIncludes

/-- `ClosureRuntimeLayer.Includes runtime` (`includesAt`). -/
def closureIncludes (program runtime : Expr) : MetaM Expr :=
  includesAt ``Concrete.Runtime.ClosureRuntimeLayer.Includes.lift
    ``Concrete.Runtime.ClosureRuntimeLayer.Includes.quiet
    (mkApp (mkConst ``EndToEnd.closureRuntimeIncludes_dispatcher) program) program runtime

/-- `RefCountRuntimeLayer.Includes runtime` (`includesAt`). -/
def refCountIncludes (program runtime : Expr) : MetaM Expr := do
  includesAt ``Concrete.Runtime.RefCountRuntimeLayer.Includes.lift
    ``Concrete.Runtime.RefCountRuntimeLayer.Includes.quiet
    (← mkAppM ``Concrete.Runtime.DataRuntimeIncludes.refCount
      #[mkApp (mkConst ``EndToEnd.dataRuntimeIncludes_dispatcher) program]) program runtime

/-- The runtime below the application layers of `runtime`: `layersBase (extend program base) =
layersBase base`, and every other runtime is its own base. -/
partial def layersBase (runtime : Expr) : Expr :=
  if runtime.isAppOfArity ``Concrete.Runtime.ClosureApplicationRuntimeLayer.extend 2 then
    layersBase runtime.appArg!
  else runtime

/-- The external function, the result and the premise `hcall` of `CallsReturn.external` for a
call of the external function at `identifier` on the values `values` (a list term) at `runtime`:
the dispatcher with application layers on it (`ClosureApplicationRuntimeLayer.extend`, the runtime
of a root) or the quiet runtime of such a runtime (`Concrete.Runtime.Interface.quiet`, the runtime
of the code of a closure). `lean_is_scalar` on a tagged word returns `1`
(`IsScalarRuntimeLayer.Includes.tagged`, at a quiet runtime `quietTagged`) and `lean_dec` on a
tagged word returns (`RefCountRuntimeLayer.Includes.taggedDec`, `quietTaggedDec`), from the layers
of the dispatcher (`EndToEnd.dataRuntimeIncludes_dispatcher`) through the application layers
(`includesAt`); the word is odd by `decide`. -/
def quietExternal (walk : Walk) (runtime : Expr) (identifier : Clight.Ident) (values : Expr) :
    MetaM (Expr × Expr × Expr) := do
  let text := identifierText identifier
  let quiet := runtime.isAppOfArity ``Concrete.Runtime.Interface.quiet 1
  let layered := if quiet then runtime.appArg! else runtime
  let base := layersBase layered
  unless !base.isAppOfArity ``Concrete.Runtime.Interface.quiet 1 &&
      (← isDefEq base (mkApp (mkConst ``EndToEnd.dispatcher) walk.program)) do
    throwError "the call of the external {text} is not at the dispatcher, an application layer \
      on it or its quiet runtime"
  let [value] := Calls.listElements values
    | throwError "the call of {text} does not have one argument"
  let value ← whnf value
  unless value.isAppOfArity ``Concrete.Value.long 1 do
    throwError "the argument of {text} is not a tagged word: {← ppExpr value}"
  let dispatcherIncludes := mkApp (mkConst ``EndToEnd.dataRuntimeIncludes_dispatcher) walk.program
  let premise (lemma : Name) (includes : Expr) : MetaM Expr := do
    let applied := mkAppN (mkConst lemma) #[walk.program, layered, includes, value.appArg!]
    let .forallE _ oddType _ _ ← whnf (← inferType applied)
      | throwError "unexpected type of {lemma}"
    return mkApp applied (← mkDecideProof oddType)
  if text == "lean_is_scalar" then
    let one ← literalOf (mkApp (mkConst ``Concrete.Value.int)
      (mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1)))
    -- `layered` has no quiet runtime in it (`base` above), so `includesAt` only lifts.
    let includes ← includesAt ``Concrete.Runtime.IsScalarRuntimeLayer.Includes.lift
      ``Concrete.Runtime.IsScalarRuntimeLayer.Includes.lift
      (← mkAppM ``Concrete.Runtime.DataRuntimeIncludes.isScalar #[dispatcherIncludes])
      walk.program layered
    return (mkConst ``AdaptedHeader.isScalar, one,
      ← premise (if quiet then ``Concrete.Runtime.IsScalarRuntimeLayer.Includes.quietTagged
        else ``Concrete.Runtime.IsScalarRuntimeLayer.Includes.tagged) includes)
  if text == "lean_dec" then
    let includes ← includesAt ``Concrete.Runtime.RefCountRuntimeLayer.Includes.lift
      ``Concrete.Runtime.RefCountRuntimeLayer.Includes.quiet
      (← mkAppM ``Concrete.Runtime.DataRuntimeIncludes.refCount #[dispatcherIncludes])
      walk.program layered
    return (mkApp2 (mkConst ``Concrete.Runtime.RefCountRuntimeLayer.unaryExternal)
        (mkConst ``LP64ClightContext.context) (toExpr text), mkConst ``Concrete.Value.undefined,
      ← premise (if quiet then ``Concrete.Runtime.RefCountRuntimeLayer.Includes.quietTaggedDec
        else ``Concrete.Runtime.RefCountRuntimeLayer.Includes.taggedDec) includes)
  throwError "the call of the external {text} has no rule at the dispatcher"

/-- The premise `applies` of `applySharedFixedAt` and `applyExclusiveFixedAt` at `runtime`:
`applies_extend` at the runtime `extend program base` of a root, `applies_extend_quiet` at its
quiet runtime, at which the code of a closure runs. -/
def appliesAt (program base runtime : Expr) : Expr :=
  if runtime.isAppOfArity ``Concrete.Runtime.Interface.quiet 1 then
    mkApp2 (mkConst ``applies_extend_quiet) program base
  else mkApp2 (mkConst ``applies_extend) program base

/-- The partial application `partialE` applied to the proof, which the kernel decides, of its next
premise. -/
def decideNext (partialE : Expr) : MetaM Expr := do
  let premise := (← whnf (← inferType partialE)).bindingDomain!
  return mkApp partialE (← mkDecideProof premise)

/-- The proof that the values `values` are tagged scalar words (`tagged_cons`, `tagged_nil`): each
is a `.long` word whose parity the kernel decides. -/
def taggedProof : List Expr → MetaM Expr
  | [] => pure (mkConst ``tagged_nil)
  | value :: values => do
    let value ← whnf value
    unless value.isAppOfArity ``Concrete.Value.long 1 do
      throwError "the fixed argument {← ppExpr value} is not a tagged word"
    let partialE ← decideNext (mkAppN (mkConst ``tagged_cons) #[value.appArg!, ← valuesList values])
    return mkApp partialE (← taggedProof values)

/-! ## S3: the code of the closure, the receiver at the owned closure and the root

One mutual block: the code of a closure may call a root of the route (`calleeComputes`), whose
receiver applies the closure of that root (`ownedFrom`). -/

mutual

/-- The `CallsReturn` derivation of `statement` (the term `statementE`) followed by `pending`
(`pendingE`) at the reader `var` and the temporaries `temps` (`tempsE`), with the value it
returns. -/
partial def plainFrom (walk : Walk) (context : Calls.Context) (var : Expr)
    (temps : List (Clight.Ident × Calls.Entry)) (tempsE : Expr) (statement : Clight.Statement)
    (pending : List Clight.Statement) (statementE pendingE : Expr) : MetaM (Expr × Expr) := do
  let base := #[context.program, context.runtime, context.functionE, var]
  let setTemp (x value : Expr) : Expr :=
    mkApp4 (mkConst ``ClightSemantics.TempEnvironment.set) context.model tempsE x value
  let skipE := Calls.quote Clight.Statement.skip
  let nilE := mkApp (mkConst ``List.nil [0]) (toTypeExpr Clight.Statement)
  match statement with
  | .sequence first second =>
    let firstE := statementE.getArg! 0
    let secondE := statementE.getArg! 1
    let restE := mkApp3 (mkConst ``List.cons [0]) (toTypeExpr Clight.Statement) secondE pendingE
    let (rest, w) ← plainFrom walk context var temps tempsE first (second :: pending) firstE restE
    return (mkAppN (mkConst ``CallsReturn.sequence)
      (base ++ #[firstE, secondE, pendingE, tempsE, w, rest]), w)
  | .label _ body =>
    let bodyE := statementE.getArg! 1
    let (rest, w) ← plainFrom walk context var temps tempsE body pending bodyE pendingE
    return (mkAppN (mkConst ``CallsReturn.label)
      (base ++ #[statementE.getArg! 0, bodyE, pendingE, tempsE, w, rest]), w)
  | .skip =>
    let next :: pending' := pending | throwError "the body ends without a return"
    let nextE := pendingE.getArg! 1
    let pendingE' := pendingE.getArg! 2
    let (rest, w) ← plainFrom walk context var temps tempsE next pending' nextE pendingE'
    return (mkAppN (mkConst ``CallsReturn.next) (base ++ #[nextE, pendingE', tempsE, w, rest]), w)
  | .setTemp x value =>
    let xE := statementE.getArg! 0
    let entry ← evalE context var temps value
    let hvalue ← Calls.everyMemory context context.valueType entry.value
    let (rest, w) ← plainFrom walk context var ((x, entry) :: temps) (setTemp xE entry.value)
      .skip pending skipE pendingE
    return (mkAppN (mkConst ``CallsReturn.setTemp)
      (base ++ #[xE, statementE.getArg! 1, pendingE, tempsE, entry.value, w, hvalue, rest]), w)
  | .call result? (.variable identifier calleeType) args =>
    let identifierE := (statementE.getArg! 1).getArg! 0
    let arguments ← entries context var temps args
    if let some (.function (.external ..)) := definitionAt? walk identifier then
      let (argumentTypes, resultType, convention) ←
        signatureOf ((statementE.getArg! 1).getArg! 1)
      let .function types _ _ := calleeType
        | throwError "the called expression does not have a function type"
      let (values, hargs) ← Calls.argumentsProof context var tempsE arguments types
      let (externalE, v, hcall) ← quietExternal walk context.runtime identifier values
      let target ← Calls.targetProof walk.evaluation walk.input walk.namesNodup identifier
        (mkAppN (mkConst ``ExternalTarget) #[context.program, context.functionE, identifierE,
          externalE, argumentTypes, resultType, convention])
      let resultOptionE := statementE.getArg! 0
      let temps' := match result? with
        | some result => (result, { value := v }) :: temps
        | none => temps
      let tempsE' := mkApp4 (mkConst ``ClightSemantics.setOptionalTemp) context.model
        resultOptionE v tempsE
      let (rest, w) ← plainFrom walk context var temps' tempsE' .skip pending skipE pendingE
      return (mkAppN (mkConst ``CallsReturn.external)
        (base ++ #[resultOptionE, identifierE, externalE, argumentTypes, resultType, convention,
          statementE.getArg! 2, pendingE, tempsE, values, v, w, target, hargs, hcall, rest]), w)
    let some result := result?
      | throwError "the call of {identifierText identifier} has no result"
    let resultE := (statementE.getArg! 0).getArg! 1
    let callee ← internalCallee walk identifier
    let (values, hargs) ← Calls.argumentsProof context var tempsE arguments
      (callee.parameters.map Prod.snd)
    let (calleeE, hcallee) ← calleeComputes walk context.runtime identifier callee values
    let calleeType ← whnfR (← inferType hcallee)
    let vs := calleeType.getArg! 3
    let v := calleeType.getArg! 4
    let target ← Calls.targetProof walk.evaluation walk.input walk.namesNodup identifier
      (mkApp4 (mkConst ``CallTarget) context.program context.functionE identifierE calleeE)
    let (rest, w) ← plainFrom walk context var ((result, { value := ← literalOf v }) :: temps)
      (setTemp resultE v) .skip pending skipE pendingE
    return (mkAppN (mkConst ``CallsReturn.call)
      (base ++ #[resultE, identifierE, calleeE, statementE.getArg! 2, pendingE, tempsE, vs, v, w,
        target, hargs, hcallee, rest]), w)
  | .assign (.variable x type) value =>
    let (hlocal, pointer?, u, v, hvalue, hcast) ← assignOf context var temps x type value
    let var' := assignedReader context var pointer?.isSome x type v
    let (rest, w) ← plainFrom walk context var' temps tempsE .skip pending skipE pendingE
    let (lemma, byValue) := match pointer? with
      | some byValue => (``CallsReturn.assignDeclared, byValue)
      | none => (``CallsReturn.assign, trueRefl)
    return (mkAppN (mkConst lemma)
      (base ++ #[Calls.quote x, Calls.quote type, statementE.getArg! 1, pendingE, tempsE, u, v, w,
        hlocal, byValue, hvalue, hcast, rest]), w)
  | .ifThenElse condition thenBranch elseBranch =>
    let (u, decision, hcondition, hbool) ← decisionOf context var temps condition
    let (branch, branchE) := if decision then (thenBranch, statementE.getArg! 1)
      else (elseBranch, statementE.getArg! 2)
    let (rest, w) ← plainFrom walk context var temps tempsE branch pending branchE pendingE
    return (mkAppN (mkConst ``CallsReturn.ifThenElse)
      (base ++ #[statementE.getArg! 0, statementE.getArg! 1, statementE.getArg! 2, pendingE,
        tempsE, u, toExpr decision, w, hcondition, hbool, rest]), w)
  | .switch discriminant cases =>
    let (u, argument, hdiscriminant, hargument) ← switchArgumentOf context var temps discriminant
    let (selected, selectedE) := selectedCases argument cases (statementE.getArg! 1)
    let (rest, w) ← plainFrom walk context var temps tempsE selected [] selectedE nilE
    return (mkAppN (mkConst ``CallsReturn.switch)
      (base ++ #[statementE.getArg! 0, statementE.getArg! 1, pendingE, tempsE, u, toExpr argument,
        w, hdiscriminant, hargument, rest]), w)
  | .goto label =>
    let body := context.function.body
    let some (target, targetE, after) ← labeled? label body (Calls.quote body) []
      | throwError "the body has no label {identifierText label} of a goto"
    let afterE := after.foldr (init := nilE) fun (_, e) rest =>
      mkApp3 (mkConst ``List.cons [0]) (toTypeExpr Clight.Statement) e rest
    let (rest, w) ← plainFrom walk context var temps tempsE target (after.map (·.1)) targetE afterE
    let continuationType := mkApp (mkConst ``ClightSemantics.Continuation) context.model
    let hfind ← withLocalDeclD `continuation continuationType fun continuation => do
      let found ← mkAppM ``Prod.mk
        #[targetE, ← mkAppM ``pendingContinuation #[afterE, continuation]]
      mkLambdaFVars #[continuation] (← mkEqRefl (← mkAppM ``Option.some #[found]))
    return (mkAppN (mkConst ``CallsReturn.goto)
      (base ++ #[statementE.getArg! 0, pendingE, tempsE, targetE, afterE, w, hfind, rest]), w)
  | .return (some value) =>
    let (w, h) ← returnProof context var temps tempsE statementE value
    return (mkAppN (mkConst ``CallsReturn.tail) (base ++ #[statementE, pendingE, tempsE, w, h]), w)
  | _ => throwError "the statement {statementE.getAppFn} of the code is not a sequence, a label, a \
      skip, a temporary, an assignment of a local variable, a call of an internal function with a \
      result or of an external function, a branch, a switch, a goto or a return of a value"

/-- The callee term of a call of the internal function `callee` at `identifier` on the values
`values` (a list term) at `runtime`, and its `Computes` theorem: `Header.Bool.computes_box` for
`lean_box`, `Header.Unbox.computes_unbox` for `lean_unbox`, the derivation of a root of the
closure route (`shape?`, `rootComputes`) at `runtime`, and otherwise the derivation of its body
(`plainComputes`). -/
partial def calleeComputes (walk : Walk) (runtime : Expr) (identifier : Clight.Ident)
    (callee : Clight.Function) (values : Expr) : MetaM (Expr × Expr) := do
  let word (what : String) : MetaM Expr := do
    let [value] := Calls.listElements values | throwError "{what} has one argument"
    let value ← whnf value
    unless value.isAppOfArity ``Concrete.Value.long 1 do
      throwError "the argument of {what} is not a long: {← ppExpr value}"
    return value.appArg!
  let functionOf (proof : Expr) : MetaM (Expr × Expr) := do
    return ((← whnfR (← inferType proof)).getArg! 2, proof)
  if identifierText identifier == "lean_box" then
    return ← functionOf (mkAppN (mkConst ``Header.Bool.computes_box)
      #[walk.program, runtime, walk.boxIds, ← word "lean_box"])
  if identifierText identifier == "lean_unbox" then
    return ← functionOf (mkAppN (mkConst ``Header.Unbox.computes_unbox)
      #[walk.program, runtime, Calls.inlineHeaderIdsE, ← word "lean_unbox"])
  let calleeE := Calls.quote callee
  if let some shape := shape? walk.evaluation.lowered.definitions callee.body then
    return (calleeE, (← rootComputes walk runtime shape callee calleeE values).1)
  return (calleeE, (← plainComputes walk runtime callee calleeE values).1)

/-- The `Computes` theorem of the internal function `function` (the term `functionE`) at
`runtime` on the values `values` (a list term), by `computes_of_callsReturn_reader` at the reader
`declaredParameterValue?` (which reads object-pointer parameters too) from the derivation of its
body (`plainFrom`), with the value it returns. -/
partial def plainComputes (walk : Walk) (runtime : Expr) (function : Clight.Function)
    (functionE values : Expr) : MetaM (Expr × Expr) := do
  let model := mkApp2 (mkConst ``Concrete.clightModel) walk.program runtime
  let parameters := mkApp (mkConst ``Clight.Function.parameters) functionE
  let byValue ← Calls.byValueParametersProof function.parameters
  let lengthEq ← mkEqRefl (← mkAppM ``List.length #[parameters])
  let casted ← castedRefl (mkAppN (mkConst ``ParametersCasted) #[model, parameters, values])
  let valueType := mkApp (mkConst ``ClightSemantics.Model.Value) model
  withLocalDeclD `memory (mkApp (mkConst ``ClightSemantics.Model.Memory) model) fun memory => do
  withLocalDeclD `temps (mkApp (mkConst ``ClightSemantics.TempEnvironment) model) fun temps => do
    let context := contextOf walk runtime function functionE memory
    let var := mkAppN (mkConst ``declaredParameterValue?) #[valueType, parameters, values]
    let (derivation, w) ← plainFrom walk context var [] temps function.body []
      (Calls.quote function.body) (Calls.quote ([] : List Clight.Statement))
    if w.containsFVar temps.fvarId! || w.containsFVar memory.fvarId! then
      throwError "the returned value depends on the temporaries or the memory"
    let reads ← withLocalDecl `x .implicit (mkConst ``Clight.Ident) fun x => do
      withLocalDecl `t .implicit (mkConst ``Clight.CType) fun t => do
      withLocalDecl `u .implicit valueType fun u => do
      withLocalDeclD `h (← mkEq (mkApp2 var x t) (← mkAppOptM ``Option.some #[valueType, u]))
          fun h => do
        mkLambdaFVars #[x, t, u, h] (mkAppN (mkConst ``member_of_declaredParameterValue?)
          #[model, parameters, values, x, t, u, h])
    return (mkAppN (mkConst ``computes_of_callsReturn_reader)
      #[walk.program, runtime, functionE, values, w, var, ← namesProof functionE, byValue,
        lengthEq, casted, reads, ← mkLambdaFVars #[temps] derivation], w)


/-- The `CallsReturnOwned` derivation of `statement` (the term `statementE`) followed by
`pending` (`pendingE`) at `owned.closure.runtime`, from the states
`InvariantStates fact var temps` of the closure state `state`, with the value it returns. -/
partial def ownedFrom (owned : Owned) (state : State) (var : Expr)
    (temps : List (Clight.Ident × Calls.Entry)) (tempsE : Expr) (statement : Clight.Statement)
    (pending : List Clight.Statement) (statementE pendingE : Expr) : MetaM (Expr × Expr) := do
  let context := owned.context
  let closure := owned.closure
  let walk := owned.walk
  let program := context.program
  let runtime := context.runtime
  let functionE := context.functionE
  let fact ← closure.fact state
  let states ← mkAppM ``InvariantStates #[fact, var, tempsE]
  let base := #[program, runtime, functionE, owned.locals, owned.owned]
  let setTemp (x value : Expr) : Expr :=
    mkApp4 (mkConst ``ClightSemantics.TempEnvironment.set) context.model tempsE x value
  let setOptional (result value : Expr) : Expr :=
    mkApp4 (mkConst ``ClightSemantics.setOptionalTemp) context.model result value tempsE
  let skipE := Calls.quote Clight.Statement.skip
  match statement with
  | .sequence first second =>
    let firstE := statementE.getArg! 0
    let secondE := statementE.getArg! 1
    let restE := mkApp3 (mkConst ``List.cons [0]) (toTypeExpr Clight.Statement) secondE pendingE
    let (rest, w) ← ownedFrom owned state var temps tempsE first (second :: pending) firstE restE
    return (mkAppN (mkConst ``CallsReturnOwned.sequence)
      (base ++ #[firstE, secondE, pendingE, states, w, rest]), w)
  | .label _ body =>
    let bodyE := statementE.getArg! 1
    let (rest, w) ← ownedFrom owned state var temps tempsE body pending bodyE pendingE
    return (mkAppN (mkConst ``CallsReturnOwned.label)
      (base ++ #[statementE.getArg! 0, bodyE, pendingE, states, w, rest]), w)
  | .skip =>
    let next :: pending' := pending | throwError "the body ends without a return"
    let nextE := pendingE.getArg! 1
    let pendingE' := pendingE.getArg! 2
    let (rest, w) ← ownedFrom owned state var temps tempsE next pending' nextE pendingE'
    return (mkAppN (mkConst ``CallsReturnOwned.next) (base ++ #[nextE, pendingE', states, w, rest]),
      w)
  | .setTemp x value =>
    let xE := statementE.getArg! 0
    let entry ← evalE context var temps value
    let hvalue ← Calls.everyMemory context context.valueType entry.value
    let (rest, w) ← ownedFrom owned state var ((x, entry) :: temps) (setTemp xE entry.value)
      .skip pending skipE pendingE
    return (mkAppN (mkConst ``CallsReturnOwned.setTempAt)
      (base ++ #[fact, var, tempsE, xE, statementE.getArg! 1, pendingE, entry.value, w, hvalue,
        rest]), w)
  | .assign (.variable x type) value =>
    let (hlocal, pointer?, u, v, hvalue, hcast) ← assignOf context var temps x type value
    let var' := assignedReader context var pointer?.isSome x type v
    let (constructor, update, byValue) := match pointer? with
      | some byValue => (``CallsReturnOwned.assignDeclared, ``setDeclaredVariable, byValue)
      | none => (``CallsReturnOwned.assign, ``setVariable, trueRefl)
    let xE := Calls.quote x
    let typeE := Calls.quote type
    -- Before the allocation the memory after the assignment is `assignedLocal` of the memory.
    let state' ← match state with
      | .start start le => do
        let assigned := mkAppN (mkConst ``assignedLocal)
          #[program, runtime, owned.locals, xE, typeE, v, start]
        pure (State.start assigned (some (← mkAppOptM ``le_assignedLocal
          #[program, runtime, owned.locals, xE, typeE, v, start, none, startLe start le])))
      | _ => pure state
    let fact' ← closure.fact state'
    let (rest, w) ← ownedFrom owned state' var' temps tempsE .skip pending skipE pendingE
    let states' ← mkAppM ``InvariantStates #[fact', var', tempsE]
    let partialE := mkAppN (mkConst ``InvariantStates.assign)
      #[program, runtime, owned.locals, fact, fact', var, tempsE, xE, typeE,
        statementE.getArg! 1, u, v, mkApp (mkConst update) context.valueType, hvalue, hcast]
    let keepType := (← whnf (← inferType partialE)).bindingDomain!
    let hkeep ← match state with
      | .object count values => do
        pure (mkAppN (mkConst ``closureObject_keepAssign)
          #[program, runtime, owned.locals, closure.block, toExpr (UInt32.ofNat count),
            closure.code, mkNatLit closure.arity, ← valuesList values, xE, typeE, v,
            owned.distinct])
      | .construction start numFixed values => do
        pure (mkAppN (mkConst ``closureConstruction_keepAssign)
          #[program, runtime, owned.locals, start, closure.code, mkNatLit closure.arity,
            mkNatLit numFixed, ← valuesList values, xE, typeE, v, owned.distinct])
      | .none => forallTelescope keepType fun xs _ => mkLambdaFVars xs xs[3]!
      | .start start _ => pure (mkAppN (mkConst ``assignedLocal_keep)
          #[program, runtime, owned.locals, start, xE, typeE, v])
    return (mkAppN (mkConst constructor)
      (base ++ #[Calls.quote x, Calls.quote type, statementE.getArg! 1, pendingE, states, states',
        w, hlocal, byValue, mkApp partialE hkeep, rest]), w)
  | .ifThenElse condition thenBranch elseBranch =>
    let (u, decision, hcondition, hbool) ← decisionOf context var temps condition
    let (branch, branchE) := if decision then (thenBranch, statementE.getArg! 1)
      else (elseBranch, statementE.getArg! 2)
    let (rest, w) ← ownedFrom owned state var temps tempsE branch pending branchE pendingE
    return (mkAppN (mkConst ``CallsReturnOwned.ifThenElseAt)
      (base ++ #[fact, var, tempsE, statementE.getArg! 0, statementE.getArg! 1,
        statementE.getArg! 2, pendingE, u, w, toExpr decision, hcondition, hbool, rest]), w)
  | .return (some value) =>
    let (w, h) ← returnProof context var temps tempsE statementE value
    return (mkAppN (mkConst ``CallsReturnOwned.tailAt)
      (base ++ #[fact, var, tempsE, statementE, pendingE, w, h]), w)
  | .call result? (.variable identifier _) args =>
    let resultOptionE := statementE.getArg! 0
    let identifierE := (statementE.getArg! 1).getArg! 0
    let argsE := statementE.getArg! 2
    let text := identifierText identifier
    let arguments ← entries context var temps args
    match definitionAt? walk identifier with
    | some (.function (.external ..)) =>
      let (argumentTypes, resultType, convention) ←
        signatureOf ((statementE.getArg! 1).getArg! 1)
      let typesOf : List Clight.CType := match statement with
        | .call _ (.variable _ (.function types _ _)) _ => types
        | _ => []
      let (values, hargs) ← Calls.argumentsProof context var tempsE arguments typesOf
      let externalTarget (externalE : Expr) : MetaM Expr :=
        Calls.targetProof walk.evaluation walk.input walk.namesNodup identifier
          (mkAppN (mkConst ``ExternalTarget)
            #[program, functionE, identifierE, externalE, argumentTypes, resultType, convention])
      if text == "lean_inc_ref" || text == "lean_inc" then
        let .object count fixed := state
          | throwError "{text} of a closure that is not an object"
        let unaryE := mkApp2 (mkConst ``Concrete.Runtime.RefCountRuntimeLayer.unaryExternal)
          (mkConst ``LP64ClightContext.context) (toExpr text)
        let externalEq ← mkEqRefl unaryE
        let other := mkApp2 (mkConst ``Concrete.Runtime.RefCountRuntimeLayer.unaryExternal)
          (mkConst ``LP64ClightContext.context) (toExpr (if text == "lean_inc" then "lean_inc_ref"
            else "lean_inc"))
        let same ← mkEq unaryE unaryE
        let different ← mkEq unaryE other
        let externalEqE := if text == "lean_inc" then
            mkApp3 (mkConst ``Or.inl) same different externalEq
          else mkApp3 (mkConst ``Or.inr) different same externalEq
        let includes ← refCountIncludes program runtime
        let count' := count + 1
        let countE := toExpr (UInt32.ofNat count)
        let countE' := toExpr (UInt32.ofNat count')
        let (rest, w) ← ownedFrom owned (.object count' fixed) var temps
          (setOptional resultOptionE (mkConst ``Concrete.Value.undefined)) .skip pending skipE
          pendingE
        return (mkAppN (mkConst ``CallsReturnOwned.incRefAt)
          (base ++ #[var, tempsE, resultOptionE, identifierE, unaryE, argumentTypes, resultType,
            convention, argsE, pendingE, w, closure.block, countE, countE', closure.code,
            mkNatLit closure.arity, ← valuesList fixed, includes, externalEqE, ← externalTarget unaryE,
            hargs, owned.inside, ← mkEqRefl countE', rest]), w)
      if text == "lean_apply_1" then
        let .object count fixed := state
          | throwError "lean_apply_1 of a closure that is not an object"
        let [_, argument] := Calls.listElements values | throwError "lean_apply_1 has two arguments"
        let applyE := mkApp
          (mkConst ``Concrete.Runtime.ClosureApplicationRuntimeLayer.applyOneExternal)
          (mkConst ``LP64ClightContext.context)
        let quiet := mkApp (mkConst ``Concrete.Runtime.Interface.quiet) closure.base
        let argumentList ← mkListLit (mkConst ``Concrete.Value) (fixed ++ [argument])
        let (hcallee, v) ← plainComputes walk quiet closure.codeFunction closure.codeFunctionE
          argumentList
        let calleeType ← mkEqRefl (mkApp (mkConst
          ``Concrete.Runtime.ClosureApplicationRuntimeLayer.calleeFunctionType)
          (mkNatLit (fixed.length + 1)))
        let target ← externalTarget applyE
        let common := #[program, closure.base, functionE, closure.codeFunctionE, owned.locals,
          owned.owned, var, tempsE, resultOptionE, identifierE, argumentTypes, resultType,
          convention, argsE, pendingE]
        -- The rules with fixed arguments, at every runtime with the rules of `lean_apply_1`.
        let fixedCommon := #[program, closure.base, runtime, functionE, closure.codeFunctionE,
          owned.locals, owned.owned, var, tempsE, resultOptionE, identifierE, argumentTypes,
          resultType, convention, argsE, pendingE]
        let plain := fixed.isEmpty && !runtime.isAppOfArity ``Concrete.Runtime.Interface.quiet 1
        let applies := appliesAt program closure.base runtime
        let fixedE ← valuesList fixed
        let tempsE' := setOptional resultOptionE v
        let literal ← literalOf v
        let temps' := match result? with
          | some result => (result, { value := literal }) :: temps
          | none => temps
        if count ≥ 2 then
          let countE := toExpr (UInt32.ofNat count)
          let countE' := toExpr (UInt32.ofNat (count - 1))
          let (rest, w) ← ownedFrom owned (.object (count - 1) fixed) var temps' tempsE' .skip
            pending skipE pendingE
          let above ← mkDecideProof (mkNot (← mkAppM ``LE.le
            #[← mkAppM ``UInt32.toInt32 #[countE], toExpr (1 : Int32)]))
          if plain then
            return (mkAppN (mkConst ``CallsReturnOwned.applySharedAt)
              (common ++ #[closure.block, countE, countE', closure.code, argument, v, w, target,
                hargs, owned.inside, above, ← mkEqRefl countE', closure.lookup, calleeType,
                hcallee, rest]), w)
          let partialE ← decideNext (mkAppN (mkConst ``CallsReturnOwned.applySharedFixedAt)
            (fixedCommon ++ #[closure.block, countE, countE', closure.code, argument, v, w, fixedE,
              applies, target, hargs, owned.inside, above, ← mkEqRefl countE']))
          return (mkAppN partialE #[← taggedProof fixed, closure.lookup, calleeType, hcallee,
            rest], w)
        unless count == 1 do throwError "lean_apply_1 of a closure of count {count}"
        let (rest, w) ← ownedFrom owned .none var temps' tempsE' .skip pending skipE pendingE
        if plain then
          return (mkAppN (mkConst ``CallsReturnOwned.applyExclusiveAt)
            (common ++ #[closure.block, closure.code, argument, v, w, target, hargs, owned.inside,
              closure.lookup, calleeType, hcallee, rest]), w)
        let partialE ← decideNext (mkAppN (mkConst ``CallsReturnOwned.applyExclusiveFixedAt)
          (fixedCommon ++ #[closure.block, closure.code, argument, v, w, fixedE, applies, target,
            hargs, owned.inside]))
        return (mkAppN partialE #[closure.lookup, calleeType, hcallee, rest], w)
      if text == "lean_alloc_closure" then
        let .start start le := state | throwError "a second lean_alloc_closure"
        let allocationE := mkApp (mkConst ``Concrete.Runtime.ClosureRuntimeLayer.allocationExternal)
          (mkConst ``LP64ClightContext.context)
        let includes ← closureIncludes program runtime
        let arityE := mkNatLit closure.arity
        let positive ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, arityE])
        let fit ← mkDecideProof (← mkAppM ``LT.lt #[arityE, mkConst ``UInt32.size])
        let (functionBlock, functionOffset) ← codePointer closure
        let block := mkApp (mkConst ``Concrete.Memory.State.nextBlock) start
        let pointer := mkApp2 (mkConst ``Concrete.Value.pointer) block
          (mkConst ``Concrete.Offset.zero)
        let temps' := match result? with
          | some result => (result, { value := pointer }) :: temps
          | none => temps
        -- After calls and assignments the closure block is the frontier of the memory `start`,
        -- above the locals of the frame (`local_ne_of_le_nextBlock`).
        let owned ← match le with
          | none => pure owned
          | some le => do
            let some entry := owned.entry
              | throwError "an allocation after calls in the frame of a receiver"
            pure { owned with
              closure := { closure with block }
              inside := le
              distinct := ← mkAppOptM ``local_ne_of_le_nextBlock
                #[none, none, none, none, none, none, none, none, entry, none, le] }
        let some numFixed := (match args with
            | [_, _, fixedArgument] => constant? fixedArgument
            | _ => none)
          | throwError "the number of fixed arguments of the closure is not a constant"
        if numFixed == 0 then
          let (rest, w) ← ownedFrom owned (.object 1 []) var temps'
            (setOptional resultOptionE pointer) .skip pending skipE pendingE
          return (mkAppN (mkConst ``CallsReturnOwned.allocationAt)
            (base ++ #[var, tempsE, resultOptionE, identifierE, argumentTypes, resultType,
              convention, argsE, pendingE, w, start, functionBlock, functionOffset, arityE,
              includes, ← externalTarget allocationE, positive, fit, hargs, rest]), w)
        let numFixedE := mkNatLit numFixed
        let numFixedFit ← mkDecideProof (← mkAppM ``LT.lt #[numFixedE, arityE])
        let (rest, w) ← ownedFrom owned (.construction start numFixed []) var temps'
          (setOptional resultOptionE pointer) .skip pending skipE pendingE
        return (mkAppN (mkConst ``CallsReturnOwned.allocationFromAt)
          (base ++ #[var, tempsE, resultOptionE, identifierE, argumentTypes, resultType,
            convention, argsE, pendingE, w, start, closure.code, arityE, numFixedE, includes,
            ← externalTarget allocationE, positive, numFixedFit, fit, hargs, rest]), w)
      if text == "lean_closure_set" then
        let .construction start numFixed fixed := state
          | throwError "lean_closure_set of a closure that is not under construction"
        let [_, _, argument] := Calls.listElements values
          | throwError "lean_closure_set has three arguments"
        let setterE := mkApp (mkConst ``Concrete.Runtime.ClosureRuntimeLayer.setterExternal)
          (mkConst ``LP64ClightContext.context)
        let fixed' := fixed ++ [argument]
        let tempsE' := setOptional resultOptionE (mkConst ``Concrete.Value.undefined)
        let arityE := mkNatLit closure.arity
        let (rest, w) ← if fixed'.length == numFixed then do
            -- The last store: the closure object of count 1 with the fixed arguments.
            let (rest, w) ← ownedFrom owned (.object 1 fixed') var temps tempsE' .skip pending
              skipE pendingE
            let (functionBlock, functionOffset) ← codePointer closure
            pure (mkAppN (mkConst ``CallsReturnOwned.ofClosureConstruction)
              (base ++ #[skipE, pendingE, var, tempsE', w, start, functionBlock, functionOffset,
                arityE, ← valuesList fixed', ← taggedProof fixed', rest]), w)
          else
            ownedFrom owned (.construction start numFixed fixed') var temps tempsE' .skip pending
              skipE pendingE
        let partialE := mkAppN (mkConst ``CallsReturnOwned.closureSetAt)
          (base ++ #[var, tempsE, resultOptionE, identifierE, argumentTypes, resultType,
            convention, argsE, pendingE, w, start, closure.code, argument, arityE,
            mkNatLit numFixed, ← valuesList fixed, ← closureIncludes program runtime,
            ← externalTarget setterE])
        let partialE ← decideNext (← decideNext partialE)
        return (mkAppN partialE #[hargs, owned.inside, rest], w)
      throwError "a call of the external function {text} in a closure derivation, whose rules take \
        the external calls lean_inc_ref, lean_inc, lean_apply_1, lean_alloc_closure and \
        lean_closure_set (a release of the closure needs the release runtime layer, which these \
        rules do not cover)"
    | some (.function (.internal callee)) =>
      let some result := result? | throwError "a call of {text} without a result"
      let resultE := resultOptionE.getArg! 1
      let (values, hargs) ← Calls.argumentsProof context var tempsE arguments
        (callee.parameters.map Prod.snd)
      if let .object count fixed := state then
        if ← passesClosure closure values then
          -- The call that the closure is handed to.
          let calleeE := Calls.quote callee
          let target ← Calls.targetProof walk.evaluation walk.input walk.namesNodup identifier
            (mkApp4 (mkConst ``CallTarget) program functionE identifierE calleeE)
          let parameters := mkApp (mkConst ``Clight.Function.parameters) calleeE
          let byValue ← Calls.byValueParametersProof callee.parameters
          let lengthEq ← mkEqRefl (← mkAppM ``List.length #[parameters])
          let casted ← castedRefl (mkAppN (mkConst ``ParametersCasted) #[context.model,
            parameters, values])
          let calleeVar := mkAppN (mkConst ``declaredParameterValue?)
            #[mkConst ``Concrete.Value, parameters, values]
          let countE := toExpr (UInt32.ofNat count)
          let vM ← mkFreshExprMVar context.valueType
          let wM ← mkFreshExprMVar context.valueType
          let partialE := mkAppN (mkConst ``CallsReturnOwned.passClosureAt)
            #[program, runtime, functionE, calleeE, owned.locals, owned.owned, var, tempsE, resultE,
              identifierE, argsE, pendingE, values, vM, wM, closure.block, countE, closure.code,
              mkNatLit closure.arity, ← valuesList fixed, target, ← namesProof calleeE, byValue, hargs,
              lengthEq, casted, owned.inside]
          let bodyType := (← whnf (← inferType partialE)).bindingDomain!
          let body ← forallTelescope bodyType fun xs _ => do
            let #[calleeLocals, entryTemps, calleeOwned, inside, distinct] := xs
              | throwError "unexpected body premise of passClosureAt"
            withLocalDeclD `memory (mkApp (mkConst ``ClightSemantics.Model.Memory) context.model)
                fun memory => do
              let calleeOwnedCtx : Owned :=
                { owned with
                  context := contextOf walk runtime callee calleeE memory
                  locals := calleeLocals, owned := calleeOwned, inside, distinct, entry := none }
              let (derivation, v) ← ownedFrom calleeOwnedCtx (.object count fixed) calleeVar []
                entryTemps callee.body [] (Calls.quote callee.body)
                (Calls.quote ([] : List Clight.Statement))
              if v.containsFVar entryTemps.fvarId! || v.containsFVar memory.fvarId! ||
                  v.containsFVar calleeLocals.fvarId! then
                throwError "the receiver's value depends on its frame or the memory"
              vM.mvarId!.assign v
              mkLambdaFVars xs derivation
          let v ← instantiateMVars vM
          let (rest, w) ← ownedFrom owned .none var ((result, { value := ← literalOf v }) :: temps)
            (setTemp resultE v) .skip pending skipE pendingE
          wM.mvarId!.assign w
          return (← instantiateMVars (mkApp2 partialE body rest), w)
      let (calleeE, hcallee) ← calleeComputes walk runtime identifier callee values
      let calleeType ← whnfR (← inferType hcallee)
      let vs := calleeType.getArg! 3
      let v := calleeType.getArg! 4
      let target ← Calls.targetProof walk.evaluation walk.input walk.namesNodup identifier
        (mkApp4 (mkConst ``CallTarget) program functionE identifierE calleeE)
      if let .start start le := state then
        -- Before the allocation the memory after the call is `Computes.calledMemory`.
        let called := mkAppN (mkConst ``Computes.calledMemory)
          #[program, runtime, calleeE, vs, v, hcallee, start]
        let le' ← mkAppOptM ``Computes.le_calledMemory
          #[program, runtime, calleeE, vs, v, hcallee, start, none, startLe start le]
        let (rest, w) ← ownedFrom owned (.start called (some le')) var
          ((result, { value := ← literalOf v }) :: temps) (setTemp resultE v) .skip pending skipE
          pendingE
        return (mkAppN (mkConst ``CallsReturnOwned.callFromAt)
          #[program, runtime, functionE, calleeE, owned.locals, owned.owned, start, var, tempsE,
            resultE, identifierE, argsE, pendingE, vs, v, w, target, hargs, hcallee, rest], w)
      let (rest, w) ← ownedFrom owned state var ((result, { value := ← literalOf v }) :: temps)
        (setTemp resultE v) .skip pending skipE pendingE
      return (mkAppN (mkConst ``CallsReturnOwned.callAt)
        (#[program, runtime, functionE, calleeE, owned.locals, owned.owned, fact, var, tempsE,
          resultE, identifierE, argsE, pendingE, vs, v, w, target, hargs, hcallee,
          ← closure.stable state fact, rest]), w)
    | _ => throwError "the call of {text} is not a call of a function of the program"
  | _ => throwError "the statement is not a sequence, a label, a skip, a temporary, a call of a \
      global function, a branch or a return of a value"


/-- The `Computes` theorem of the root `function` (the term `functionE`) of the shape `shape` on
the arguments `arguments` at `runtime`, an application layer
`ClosureApplicationRuntimeLayer.extend program base` or its quiet runtime (`closureBase?`), with
the value it returns: `computes_of_callsReturnOwned` at the reader `withCodePointers` of the code
pointer of the closure, whose block is that of `exists_codeBlock_of_member`, over the parameter
values (`declaredParameterValue?`). The code of the closure runs at the quiet runtime of `base`. -/
partial def rootComputes (walk : Walk) (runtime : Expr) (shape : Shape)
    (function : Clight.Function) (functionE arguments : Expr) : MetaM (Expr × Expr) := do
  let program := walk.program
  let some base := closureBase? runtime
    | throwError "the runtime of a root is not an application layer or its quiet runtime"
  let model := mkApp2 (mkConst ``Concrete.clightModel) program runtime
  let valueType := mkApp (mkConst ``ClightSemantics.Model.Value) model
  let some (.function (.internal codeFunction), codeMember) ←
      Calls.dispatcherMember? walk.evaluation walk.input shape.code
    | throwError "the code of the closure is not an internal function of the program"
  let codeFunctionE := Calls.quote codeFunction
  let exists_ := mkAppN (mkConst ``exists_codeBlock_of_member)
    #[program, walk.namesNodup, Calls.quote shape.code, codeFunctionE, codeMember, runtime]
  let existsType ← whnfR (← inferType exists_)
  let #[blockType, predicate] := existsType.getAppArgs
    | throwError "unexpected statement of exists_codeBlock_of_member"
  let wM ← mkFreshExprMVar valueType
  let goal := mkAppN (mkConst ``Computes) #[program, runtime, functionE, arguments, wM]
  let proof ← withLocalDeclD `block blockType fun block => do
    let both := predicate.beta #[block]
    withLocalDeclD `found both fun found => do
      let some (symbolType, lookupType) := both.and? | throwError "unexpected block statement"
      let symbol := mkApp3 (mkConst ``And.left) symbolType lookupType found
      let lookupAll := mkApp3 (mkConst ``And.right) symbolType lookupType found
      let lookup := mkApp lookupAll base
      let pairType ← mkAppM ``Prod #[mkConst ``Clight.Ident, mkConst ``Concrete.Block]
      let codes ← mkListLit pairType [← mkAppM ``Prod.mk #[Calls.quote shape.code, block]]
      let parameters := mkApp (mkConst ``Clight.Function.parameters) functionE
      let inner := mkAppN (mkConst ``declaredParameterValue?)
        #[mkConst ``Concrete.Value, parameters, arguments]
      let var := mkApp2 (mkConst ``withCodePointers) codes inner
      let absent ← mkDecideProof (mkNot (← mkAppM ``Membership.mem
        #[← mkAppM ``List.map #[← mkAppOptM ``Prod.fst #[mkConst ``Clight.Ident,
            mkConst ``Clight.CType],
          ← mkAppM ``HAppend.hAppend #[parameters,
            mkApp (mkConst ``Clight.Function.variables) functionE]], Calls.quote shape.code]))
      let codesGlobal := mkAppN (mkConst ``codesGlobal_singleton)
        #[program, runtime, functionE, Calls.quote shape.code, block, absent, symbol]
      let reads := mkAppN (mkConst ``reads_withCodePointers)
        #[program, runtime, functionE, arguments, codes, codesGlobal]
      let byValue ← Calls.byValueParametersProof function.parameters
      let lengthEq ← mkEqRefl (← mkAppM ``List.length #[parameters])
      let casted ← if function.parameters.isEmpty then pure (mkConst ``True.intro)
        else castedRefl (mkAppN (mkConst ``ParametersCasted) #[model, parameters, arguments])
      let partialE := mkAppN (mkConst ``computes_of_callsReturnOwned)
        #[program, runtime, functionE, arguments, wM, var, ← namesProof functionE, byValue,
          lengthEq, casted, reads]
      let bodyType := (← whnf (← inferType partialE)).bindingDomain!
      let body ← forallBoundedTelescope bodyType (some 5) fun xs existsS => do
        let #[initialMemory, locals, entryTemps, bodyMemory, entry] := xs
          | throwError "unexpected body premise"
        let #[statesType, statesPredicate] := existsS.getAppArgs
          | throwError "unexpected body premise"
        let pairS := statesPredicate.beta #[← mkFreshExprMVar statesType]
        let some (_, derivationType) := pairS.and? | throwError "unexpected body premise"
        let ownedE := derivationType.getArg! 4
        withLocalDeclD `memory (mkApp (mkConst ``ClightSemantics.Model.Memory) model)
            fun memory => do
          let closure : Closure :=
            { base, runtime
              block := mkApp (mkConst ``Concrete.Memory.State.nextBlock) bodyMemory
              code := mkApp2 (mkConst ``Concrete.Value.pointer) block
                (mkConst ``Concrete.Offset.zero)
              codeFunction, codeFunctionE, lookup, arity := shape.arity }
          let nextBlock := mkApp (mkConst ``Concrete.Memory.State.nextBlock) bodyMemory
          let inside := mkApp (mkConst ``Nat.le_refl)
            (mkApp (mkConst ``Clight.Positive.toNat) nextBlock)
          let distinct := mkAppN (mkConst ``local_ne_nextBlock_of_functionEntry)
            #[program, runtime, functionE, arguments, initialMemory, bodyMemory, locals,
              entryTemps, entry]
          let owned : Owned :=
            { walk, closure, context := contextOf walk runtime function functionE memory
              locals, owned := ownedE, inside, distinct, entry := some entry }
          let start := State.start bodyMemory none
          let (derivation, w) ← ownedFrom owned start var [] entryTemps function.body []
            (Calls.quote function.body) (Calls.quote ([] : List Clight.Statement))
          if w.hasFVar then throwError "the returned value depends on the frame"
          wM.mvarId!.assign w
          let fact ← closure.fact start
          let states ← mkAppM ``InvariantStates #[fact, var, entryTemps]
          let initial ← mkAppM ``And.intro #[← mkEqRefl bodyMemory,
            ← mkAppM ``And.intro #[← mkEqRefl var, ← mkEqRefl entryTemps]]
          let pair := (← instantiateMVars (statesPredicate.beta #[states]))
          let some (initialType, derivationType) := pair.and? | throwError "unexpected body"
          let proof := mkApp4 (mkConst ``And.intro) initialType derivationType initial derivation
          let level ← getLevel statesType
          mkLambdaFVars xs (mkApp4 (mkConst ``Exists.intro [level]) statesType
            (← instantiateMVars statesPredicate) states proof)
      mkLambdaFVars #[block, found] (mkApp partialE body)
  let w ← instantiateMVars wM
  if w.hasMVar then throwError "the returned value of the root is not computed"
  let goal ← instantiateMVars goal
  return (← instantiateMVars (mkAppN (mkConst ``Exists.elim [← getLevel blockType])
    #[blockType, predicate, goal, exists_, proof]), w)

end

/-! ## S4: the level-(3) claim -/

/-- The internal functions of `definitions` that the functions at `roots` reach by calls
(`Calls.reachedFunctions`), each once. -/
def reachedFrom (definitions : List (Clight.Ident × Clight.GlobDef)) (roots : List Clight.Ident) :
    List Clight.Ident :=
  roots.foldl (init := []) fun found root =>
    found ++ (Calls.reachedFunctions definitions root).filter (!found.contains ·)

/-- The functions of the level-(3) claim of the root at `root` with the code `code`: those that
the root, the code and every internal function of `definitions` at a callee type of
`lean_apply_1` (`ClosureApplicationRuntimeLayer.calleeFunctionType`, the functions of
`applyCalleesCheck`) reach. -/
def closureFunctions (definitions : List (Clight.Ident × Clight.GlobDef))
    (root code : Clight.Ident) : List Clight.Ident :=
  let callees := definitions.filterMap fun (identifier, definition) =>
    match definition with
    | .function (.internal function) =>
      if LeanCodegen.Source.Claim.typeBeq (ClightSemantics.functionType function)
          (Concrete.Runtime.ClosureApplicationRuntimeLayer.calleeFunctionType
            function.parameters.length) then some identifier else none
    | _ => none
  reachedFrom definitions (root :: code :: callees)

/-- The big-number functions of `lean.h` that the functions `functions` of the definitions
`definitions` call outside `Header.closureAllowed`, each once: `Calls.calledBignums` at the
definitions without the externals of `Header.closureAllowed` (`lean_alloc_closure`,
`lean_closure_set`, `lean_apply_1` and those of the dispatcher). It fails at any other external
function. -/
def closureBignums (definitions : List (Clight.Ident × Clight.GlobDef))
    (functions : List Clight.Ident) : MetaM (List Clight.ExternalFunction) :=
  Calls.calledBignums (definitions.filter fun (_, definition) =>
    match definition with
    | .function (.external external _ _ _) => !Header.closureAllowed.contains external
    | _ => true) functions

/-- The level-(3) claim of the root `target` (a `Calls.Node` with the scalar signature of the root)
with the Clight function `functionE` in the program `program` with the distinct definition names
`namesNodup`, for the function `fn`, from `computes`, the proof of `∀ a, Computes program
(ClosureApplicationRuntimeLayer.extend program (dispatcher program)) function …`:
`Header.totalCorrect_of_computes_applyCalleesCheck` at the functions `functions`
(`closureFunctions`) and the externals `Header.closureAllowed ++ bignums` (`closureBignums`), whose
checks and the check that every function of `bignums` is a big-number function of `lean.h`
(`Header.functional_of_mem_closureAllowed`) the kernel decides, with the root's membership and
lookup (`Calls.closedChecks`: with the identifiers compared as numbers), as the components of one
auxiliary lemma (`Calls.sharedChecks`), which `root.observed`
of `certified_decide` takes too (`closureConstantTotal?`). At `depth` application layers
above 1 the proof of `computes` is at `ClosureApplicationRuntimeLayer.tower program
(dispatcher program) depth` and the claim is
`Header.totalCorrect_of_computes_applyCalleesCheck_tower` at `depth`. -/
def closureTotal (program namesNodup : Expr) (functions : List Clight.Ident)
    (bignums : List Clight.ExternalFunction) (target : Calls.Node) (depth : Nat)
    (functionE fn computes : Expr) : MetaM Expr := do
  let signature := target.signature
  let (argsE, outE, injE) ← Calls.rootEncodings target
  let functionsE := toExpr functions
  let externalType := mkConst ``Clight.ExternalFunction
  let bignumsE := Calls.quote bignums
  let allowed ← mkAppM ``HAppend.hAppend #[mkConst ``Header.closureAllowed, bignumsE]
  let tt := mkConst ``Bool.true
  let calleesType ← mkEq (mkApp2 (mkConst ``Header.applyCalleesCheck) program functionsE) tt
  let bignumsType ← mkEq
    (mkApp3 (mkConst ``List.all [0]) externalType bignumsE (mkConst ``EndToEnd.bignumExternal)) tt
  let identifier := toExpr target.identifier
  let #[closedCheck, externalsCheck, calleesCheck, bignumsCheck, member, lookup] ←
      Calls.closedChecks program functionsE allowed functions target.identifier functionE
        #[(calleesType, ← mkDecideProof calleesType), (bignumsType, ← mkDecideProof bignumsType)]
    | throwError "closureTotal: unexpected number of checks"
  let allowedFunctional := mkApp2 (mkConst ``Header.functional_of_mem_closureAllowed) bignumsE
    bignumsCheck
  let common := #[signature.inputType, signature.resultType, program, functionsE, allowed,
    namesNodup, closedCheck, externalsCheck, allowedFunctional, calleesCheck, identifier, member,
    functionE, lookup, argsE, outE, injE, fn]
  if depth == 1 then
    return mkAppN (mkConst ``Header.totalCorrect_of_computes_applyCalleesCheck)
      (common.push computes)
  return mkAppN (mkConst ``Header.totalCorrect_of_computes_applyCalleesCheck_tower)
    (common ++ #[mkNatLit depth, computes])

/-! ## S5: the route -/

/-- The index and shape of `f` in `evaluation` when its lowered body has the shape of the closure
route (`shape?`) with one argument missing (the arity is one more than the number of fixed
arguments), the closures that `lean_apply_1` runs. -/
def candidate? (evaluation : Evaluation) (f : Name) : Option (Nat × Shape) := do
  let index ← evaluation.definitions.findIdx? (·.declaration.name == f)
  let definition ← evaluation.definitions[index]?
  let shape ← shape? evaluation.lowered.definitions definition.lowered.function.body
  guard (shape.arity == shape.numFixed + 1)
  return (index, shape)

/-- The name of the `Computes` theorem of the closure route for `f`. -/
def computesName (f : Name) : Name := f ++ `codegen ++ `closureComputes

/--
C: the closure route for the declaration `f`, whose C definition is the definition `index` of
`evaluation` (the evaluation `evaluationE` of the recording `recordE` under
`Config.lp64InlineClosure`, with the facts `validE` and the checks `checksE`) of the shape `shape`
(`candidate?`). `rejection` is the rejection of the selection phase, whose reason the reason of
the route extends. The route adds the input `f.codegen.input`, the program `f.codegen.program` and
the function `f.codegen.function`, the theorem `f.codegen.closureComputes`
(`rootComputes`: the root's call on no argument at
`ClosureApplicationRuntimeLayer.extend program (dispatcher program)`, or at the tower of
application layers on the dispatcher whose height is one more than the number of roots nested in
the code (`nesting`), returns the value that the derivations of the root, the receiver and the
code compute) and `f.codegen.total` (`closureTotal`, for `f`), and audits their axioms.
-/
def certifyClosure (spent : IO.Ref (Nat × Array StepCost)) (f : Name) (evaluation : Evaluation)
    (index : Nat) (shape : Shape) (recordE evaluationE validE checksE : Expr)
    (kernelHeartbeats : Array (String × Nat)) (rejection : Rejection) : DecisionM Certified := do
  let push (cost : StepCost) : DecisionM Unit :=
    spent.modify fun (nodes, costs) => (nodes, costs.push cost)
  let fail {α : Type} (reason : String) : DecisionM α :=
    throwThe Rejection { rejection with reason := s!"{rejection.reason}\n  closure: {reason}" }
  let ns := f ++ `codegen
  let mut mark ← Mark.now
  let some definition := evaluation.definitions[index]?
    | fail s!"{f} has no C definition in the evaluation"
  let code ← match definition.declaration.value with
    | .code code => pure code
    | .extern _ => fail "the declaration is extern"
  let inputName := ns ++ `input
  let inputE := mkConst inputName
  let programName := ns ++ `program
  let functionName := ns ++ `function
  inPhase "S (selection)" do
    addDefinition inputName (mkConst ``Closing.Input)
      (← callsInputOf recordE evaluationE validE checksE index true)
      s!"The C definition of `{f}` in `{ns ++ `evaluation}`: the input of the closure route."
  inPhase "I (instantiation)" do
    let program := mkApp (mkConst ``Closing.Input.program) inputE
    let function := mkApp (mkConst ``Closing.Input.function) inputE
    addDefinition programName (← inferType program) program
      s!"The CompCert program assembled from the C file of `{ns ++ `record}`, with the \
        checked composite environment of the header of `Config.lp64InlineClosure`."
    addDefinition functionName (← inferType function) function
      s!"The Clight function of the C definition of `{f}`."
  push (← StepCost.since mark "input" [inputName, programName, functionName])
  mark ← Mark.now
  let signature ← match ← inPhase "S (selection)"
      (scalarSignature? f definition.declaration.params.toList) with
    | .ok signature => pure signature
    | .error reason => fail reason
  unless signature.scalars.isEmpty do fail s!"the root {f} has parameters"
  let .ok boxIds := RuntimeHeaderClight.identifiers LP64ClightContext.context
    | fail "the initialization slice of the header has no identifiers"
  let programE := mkConst programName
  let functionE := mkConst functionName
  -- One application layer for the closure of the root and one for each root nested in its code,
  -- within as many steps as there are definitions (a chain of calls without a cycle).
  let depth := nesting evaluation.lowered.definitions evaluation.lowered.definitions.length
    shape.code + 1
  let runtime := (List.range depth).foldl (init := mkApp (mkConst ``EndToEnd.dispatcher) programE)
    fun layer _ =>
      mkApp2 (mkConst ``Concrete.Runtime.ClosureApplicationRuntimeLayer.extend) programE layer
  let runtimeText := if depth == 1 then
      s!"ClosureApplicationRuntimeLayer.extend {programName} (dispatcher {programName})"
    else s!"ClosureApplicationRuntimeLayer.tower {programName} (dispatcher {programName}) {depth}"
  let arguments := mkApp (mkConst ``List.nil [0]) (mkApp (mkConst ``ClightSemantics.Model.Value)
    (mkApp2 (mkConst ``Concrete.clightModel) programE runtime))
  let walk : Walk := {
    evaluation, input := inputE, program := programE
    namesNodup := ← inPhase "I (instantiation)" (Calls.namesNodup inputE)
    boxIds := Calls.quoteInitializationIdentifiers boxIds }
  let function := definition.lowered.function
  let identifier := LP64ClightContext.sourceIdentifier definition.definition.name
  let target : Calls.Node := {
    name := f, index, function, identifier, input := inputE, signature
    computes := computesName f }
  -- The `Computes` theorem of the root, derived under the recursion limit `recordingRecDepth`:
  -- under the default limit the derivation of the goal `Bool.eq_false_or_eq_true` stops with
  -- 'maximum recursion depth has been reached'.
  let computesAttempt : TermElabM (Except String (Expr × KernelCost)) := do
    tryCatchRuntimeEx (withOptions (maxRecDepth.set · recordingRecDepth) do
      let (proof, w) ← rootComputes walk runtime shape function functionE arguments
      let type ← inferType proof
      let cost ← addCallsTheorem (computesName f) type proof
        s!"At `{runtimeText}`, the call of the Clight function of `{f}` in `{programName}` on no argument returns \
          `{← ppExpr w}` from every memory, to every continuation \
          (`Runtime.Header.Inline.Computes`): `computes_of_callsReturnOwned` on the derivation \
          of `CallsReturnOwned` on its lowered body, which allocates a closure of its code \
          `{identifierText shape.code}` and passes it to `{identifierText shape.receiver}`, whose \
          derivation is at the owned closure object, and the `Computes` theorems of the code \
          at the arguments of its applications."
      return .ok (type, cost))
      fun error => return .error (← error.toMessageData.toString)
  let computesKernel ← match ← computesAttempt with
    | .ok (_, cost) => pure cost
    | .error reason => fail s!"the body of {f}: {reason}"
  push (← StepCost.since mark "computes" [computesName f] computesKernel)
  mark ← Mark.now
  let totalName := ns ++ `total
  let totalAttempt : TermElabM (Except String KernelCost) := do
    tryCatchRuntimeEx (withOptions (maxRecDepth.set · recordingRecDepth) do
      let definitions := Calls.dispatcherDefinitions evaluation
      let functions := closureFunctions definitions identifier shape.code
      let bignums ← closureBignums definitions functions
      let fn := mkLambda `a .default signature.inputType (mkConst f)
      let computes := mkLambda `a .default signature.inputType (mkConst (computesName f))
      let value ← closureTotal programE walk.namesNodup functions bignums target depth functionE
        fn computes
      let type ← inferType value
      return .ok (← addCallsTheorem totalName type value s!"**Level 3 at Clight** \
        (`Source.Claim.TotalCorrect` over `Source.Claim.clightSystem`) at `{runtimeText}`: every \
        execution of the Clight function of `{f}` from a call with a call continuation, from \
        every memory, ends, and every outcome at which it ends is the Clight value of the \
        scalar of `{f}`. From `{computesName f}`, by \
        `Tactic.Header.totalCorrect_of_computes_applyCalleesCheck{if depth == 1 then "" else "_tower"}` \
        over the functions that the \
        Clight function of `{f}`, its code and the callees of `lean_apply_1` reach \
        (`ClosureRoute.closureFunctions`) and the externals `Tactic.Header.closureAllowed` and \
        the big-number functions of `lean.h` that they call (`ClosureRoute.closureBignums`)."))
      fun error => return .error (← error.toMessageData.toString)
  let totalKernel ← match ← totalAttempt with
    | .ok cost => pure cost
    | .error reason => fail s!"the total theorem of {f}: {reason}"
  push (← StepCost.since mark "total" [totalName] totalKernel)
  let kernelHeartbeats := kernelHeartbeats ++
    #[(s!"computes {f}", computesKernel.heartbeats), ("total", totalKernel.heartbeats)]
  let theorems := #[computesName f, totalName]
  mark ← Mark.now
  let found ← inPhase "A (audit)" (Axioms.offenders theorems Axioms.defaultAllowed)
  unless found.isEmpty do
    reject "A (audit)" s!"axioms outside {Axioms.defaultAllowed}: \
      {found.toList.map fun (name, axioms) => s!"{name}: {axioms.toList}"}"
  let axioms ← inPhase "A (audit)" do
    let mut all : Array Name := #[]
    for name in theorems do
      for axiomName in ← collectAxioms name do
        unless all.contains axiomName do all := all.push axiomName
    return all
  push (← StepCost.since mark "audit" [])
  return {
    fragment := "closure"
    refines := computesName f, kind := .computes
    returns? := none
    returnsReason? := some s!"the Computes theorem of the closure route is at `{runtimeText}`, \
      and `EndToEnd.Returns.of_computes` takes it at every runtime interface"
    total? := some totalName, totalScope? := none
    totalReason? := some s!"stated at `{runtimeText}`"
    axioms, kernelHeartbeats, nodes := code.size, costs := (← spent.get).2 }

/-! ## S6: the observation -/

/-- The statement and proof that the Clight system of `root.codegen.total` of the closure route
is totally correct for the constant `value` (`Bool.true` or `Bool.false`): the proof of
`root.codegen.total` (`closureTotal`) at the function `fun _ => value`, with the same
`root.codegen.closureComputes`, whose returned value the kernel compares with the Clight value of
the scalar of `value`, at one application layer or at a tower of them (`_tower`). -/
def closureConstantTotal? (root value : Name) : MetaM (Except String (Expr × Expr)) := do
  let some info := (← getEnv).find? (root ++ `codegen ++ `total)
    | return .error s!"{root ++ `codegen ++ `total} is not in the environment"
  let some proof := info.value? (allowOpaque := true)
    | return .error s!"{root ++ `codegen ++ `total} has no value"
  unless proof.isAppOfArity ``Header.totalCorrect_of_computes_applyCalleesCheck 19 ||
      proof.isAppOfArity ``Header.totalCorrect_of_computes_applyCalleesCheck_tower 20 do
    return .error s!"{root ++ `codegen ++ `total} is not a claim of the closure route"
  let args := proof.getAppArgs
  let args := args.set! 17 (mkLambda `a .default args[0]! (mkConst value))
  let proof := mkAppN proof.getAppFn args
  return .ok (← inferType proof, proof)

end LeanCodegen.Tactic.Codegen.ClosureRoute

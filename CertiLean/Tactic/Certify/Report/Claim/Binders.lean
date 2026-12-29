/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Address.Placement
public import CertiLean.Tactic.Certify.Process.Observe
public import CertiLean.Tactic.Certify.Report.Claim.Premises
public import CertiLean.Tactic.Certify.Report.Claim.Formatters

/-!
# The binders of a claim that need no premise in the report

The report states the premises of a claim by the head of its statement and by the hypotheses that it knows
(`claimForm?`, `namedRunPremises`). A statement can have other leading binders, and one that nobody can meet, as
`False` or a value of `PLift False`, makes it true of every function. So the report accounts for every
binder: `unlistedPremises` names each one that is not of the closed list below, whatever it is.

* a variable of a type that has values, as the data of the models, one that a return claim passes to its function,
  or the member of a family of header rows (`isClaimVariable`);
* a hypothesis that says what such a variable ranges over (`rangeOf?`), one for each variable. A local name of a C
  function can be different from several others;
* a hypothesis on the runs of closures (`closureHypotheses`), which the field `closuresRun` states;
* a hypothesis that `namedRunPremise?` states as a premise, or the premises of a claim about a static read
  (`staticReads`);
* the premise `System.Platform.numBits = 64` of a claim about a header function, or of its row, which the field
  `headerRow` states (`headerPlatform`).

A range and a condition on closure calls are compared as a whole with the statement that certify makes
(`CertiLeanCertify.Template`), and one that differs from it anywhere is named. So is the part of a claim from argument
trees that follows its forest (`treesClaim?`). A form on the runs of closures and a premise with a text of its own are
known by their heads, and the report states them.

This is code of the report: it states no theorem.
-/

public meta section

namespace CertiLeanCertify

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The types with a value whatever their parameters are, so that a variable of one hides no
hypothesis: the data of the source and target models that a claim holds for all of, with the program and the local
names of the C function in a claim about a header function, the sets of calls, the relations between foreign calls and
their answers (a claim holds for each of them, and `answersScope` says which runs that covers), and the types of Lean that
hold the arguments of a function. An encoding of any type is one: `Encoding.tagged` past
the small numbers, which no Clight value holds, encodes every type. The two opaque formatters
have an answer on every input (`FloatText.answers_nonempty`). `Address.Placement.slots`
and `BlockAllocation.entry` supply address plans and caller worlds. Process classes have
witnesses (`ChildProcess.inputs`). -/
def variableTypes : List Name := [
  ``CertiLean.CompCert.V318.Concrete.Runtime.FloatText.Answers,
  ``Address.Placement, ``BlockAllocation, ``CertiLean.Source.Model.Process.Classes,
  ``CheckedProgram, ``Clight.Ident, ``Interface, ``MpzGhost, ``SourceCalls, ``CertiLean.Source.Model.ForeignAnswers,
  ``CertiLean.CompCert.V318.Concrete.Value,
  ``CertiLean.CompCert.V318.Concrete.Memory.State, ``CertiLean.GlobalInfo, ``CertiLean.Runtime.State,
  ``CertiLean.Runtime.Value, ``SourceValue, ``CertiLean.Runtime.Address, ``SourceAddress,
  ``CertiLean.Source.Claim.Encoding,
  ``Name, ``Unit, ``PUnit, ``Bool, ``Nat, ``Int, ``Char, ``String, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize,
  ``Int8, ``Int16, ``Int32, ``Int64, ``ISize, ``Block, ``Float, ``Float32, ``List, ``Array, ``Option]

/-- Whether some value meets the predicate `range` of a subtype, one of those of the arguments that have a
tagged word: a `Nat` below `2 ^ 63`, or a small `Int`. Both hold of zero. -/
def isArgumentRange (range : Expr) : Bool :=
  range.isConstOf ``CertiLean.Source.Model.IntSmall ||
    range == CertiLean.Tactic.Certify.LeanScalar.smallNatPredicate

/-- Whether a variable of the type `type` passes a number that has a tagged word: a subtype at a range of
`isArgumentRange`, or a pair with such a component. A claim about every value of this type says nothing of a call with a
big number there. -/
partial def isTaggedNumber (type : Expr) : Bool :=
  let type := type.consumeMData
  match type.getAppFn.constName?, type.getAppArgs with
  | some ``Prod, components => components.any isTaggedNumber
  | some ``Subtype, #[_, range] => isArgumentRange range
  | _, _ => false

/-- Whether every type of the form `type` has a value, so that a variable of it asks nothing of a caller: one of
`variableTypes`, a sort, a state or value of the source model, a function type into such a type (a relation
among them), a pair of such types, or the subtype of such a type at a range of `isArgumentRange`. -/
partial def isVariable (type : Expr) : Bool :=
  let type := type.consumeMData
  match type with
  | .sort _ => true
  | .forallE _ _ body _ => isVariable body
  | _ => match type.getAppFn.constName?, type.getAppArgs with
    | some ``Prod, components => components.all isVariable
    | some ``Subtype, #[data, range] => isVariable data && isArgumentRange range
    | some ``CertiLean.RuntimeModel.State, #[model] | some ``CertiLean.RuntimeModel.Value, #[model] =>
        model.isAppOf ``CertiLean.Runtime.model
    | some name, _ => variableTypes.contains name
    | none, _ => false

/-- The function that the claim `claim` is about: the name before its last component `certified`. -/
def claimFunction? : Name → Option Name
  | .str f "certified" => some f
  | .str p _ | .num p _ => claimFunction? p
  | .anonymous => none

/-- The call of `function` whose value the claim with the conclusion `conclusion` gives, with the number of variables of
its own that it is below; none for another conclusion or another value. The last argument of `Returns`, `ReturnsAtCalls`
and `Computes` is the encoding of the result, applied to that call as the last argument of each step. That of
`TotalCorrect` is the value as a function of the arguments. In a conjunction it is that of the left side, or of the
right side when that has none. -/
partial def resultCall? (function : Name) (conclusion : Expr) : Option (Expr × Nat) :=
  let conclusion := conclusion.consumeMData
  if conclusion.isAppOfArity ``And 2 then
    (resultCall? function conclusion.appFn!.appArg!).orElse fun _ => resultCall? function conclusion.appArg!
  else if conclusion.isAppOfArity ``CertiLean.EndToEnd.Returns 4 ||
      conclusion.isAppOfArity ``CertiLean.EndToEnd.ReturnsAtCalls 5 ||
      conclusion.isAppOfArity ``CertiLean.Runtime.Header.Inline.Computes 5 then
    (value conclusion.appArg!).map (·, 0)
  else if conclusion.isAppOf ``CertiLean.Source.Claim.TotalCorrect then below conclusion.appArg! 0
  else none
where
  /-- The call below the steps of an encoding. -/
  value (e : Expr) : Option Expr :=
    let e := e.consumeMData
    if e.getAppFn.isConstOf function then some e else if e.isApp then value e.appArg! else none
  /-- The call below the variables of a function, `depth` of them so far. -/
  below (e : Expr) (depth : Nat) : Option (Expr × Nat) :=
    match e.consumeMData with
    | .lam _ _ body _ => below body (depth + 1)
    | e => (value e).map (·, depth)

/-- The variable of which `e` is a component, a de Bruijn index at `e`, with the projections from pairs that lead to the
component, the outermost pair first, `false` for the first component and `true` for the second; none for another
expression. -/
partial def component? (e : Expr) (inner : List Bool := []) : Option (Nat × List Bool) :=
  match e.consumeMData with
  | .bvar index => some (index, inner)
  | .proj ``Prod field e => component? e ((field == 1) :: inner)
  | e => if e.isAppOfArity ``Prod.fst 3 then component? e.appArg! (false :: inner)
      else if e.isAppOfArity ``Prod.snd 3 then component? e.appArg! (true :: inner) else none

/-- The types of the first `count` parameters of a function of the type `type`, through definitions such as
`DecidableEq`, each below the ones before it. -/
partial def parameterTypes (env : Environment) (type : Expr) (count : Nat) : List Expr :=
  match count, withoutLets type with
  | 0, _ => []
  | count + 1, .forallE _ domain body _ => domain.consumeMData :: parameterTypes env body count
  | count, conclusion => match conclusion.getAppFn with
    | .const name levels => match env.find? name with
      | some (.defnInfo info) => parameterTypes env
          ((info.value.instantiateLevelParams info.levelParams levels).beta conclusion.getAppArgs) count
      | _ => []
    | _ => []

/-- The components of the first variable of `body` that the claim `claim` passes to its function, in the call whose value
it gives (`resultCall?`), each with the type that the function declares for that parameter, and the number of variables
that the call is below. A type can depend on the arguments before it, as `[Nonempty α]` does or the proof of a condition
on two numbers, when all the arguments that such types name, those of the other parameters too, are different components
of variables of the claim, none of them a part of another. At one variable for two arguments, or at an argument that is
no variable, conditions on them can be ones that nobody meets together, and these types are left out. -/
def passedComponents (env : Environment) (claim : Name) (body : Expr) : List (List Bool × Expr) × Nat := Id.run do
  let some function := claimFunction? claim | return ([], 0)
  let some info := env.find? function | return ([], 0)
  let body := withoutLets body
  let some (call, inner) := resultCall? function body.getForallBody | return ([], 0)
  let depth := body.getNumHeadForalls + inner
  let arguments := call.getAppArgs
  let components := arguments.map (component? ·)
  let types := parameterTypes env (info.instantiateTypeLevelParams call.getAppFn.constLevels!) arguments.size
  let apart : Nat × List Bool → Nat × List Bool → Bool := fun (index, path) (other, second) =>
    index != other || !path.isPrefixOf second && !second.isPrefixOf path
  -- The parameters that are components of variables, each with those that its type names; not one that names another argument.
  let variables := types.zipIdx.filterMap fun (type, position) => do
    let component ← components[position]?.join
    let needed := (List.range position).filter fun before => type.hasLooseBVar (position - 1 - before)
    guard (needed.all fun before => (components[before]?.join).isSome)
    return (type.instantiateRev (arguments.extract 0 position), component, needed)
  let sources := (variables.flatMap (·.2.2)).eraseDups.filterMap (components[·]?.join)
  let free := sources.Pairwise fun first second => apart first second
  let passed := variables.filterMap fun (type, (index, path), needed) =>
    if index == depth && (needed.isEmpty || free) then some (path, type) else none
  return (passed, depth)

/-- Whether `domain`, in front of the rest `body`, is the type of the members in a header row `claim` that is stated for a
family of functions (`@[inline_family]`). The table applies the row to members, so the type has values. -/
def isFamily (env : Environment) (claim : Name) (domain body : Expr) : Bool :=
  (env.find? claim).any (fun info => match info.type.consumeMData with
    | .forallE _ first rest _ => first == domain && rest == body
    | _ => false) &&
    (CertiLean.Tactic.Header.Inline.rowExtension.getState env).any fun row => row.claim == claim && row.member?.isSome

/-- Whether a variable of type `domain`, in front of the rest `body` of the claim `claim`, asks nothing of a caller: it is
the member of a family (`isFamily`), or each component of it has a type of `isVariable`, or is an argument of the function
in the call that the claim is about, at a parameter of that type (`passedComponents`). A caller of the function has such
an argument, whatever the type is. -/
def isClaimVariable (env : Environment) (claim : Name) (domain body : Expr) : Bool :=
  isVariable domain || isFamily env claim domain body ||
    let (passed, depth) := passedComponents env claim body
    -- The types of `passed` are below the variable and all that follow it.
    go passed [] (domain.liftLooseBVars 0 (depth + 1))
where
  /-- The same for the component `path` of the type `type`, when the components `passed` are arguments. -/
  go (passed : List (List Bool × Expr)) (path : List Bool) (type : Expr) : Bool :=
    isVariable type || passed.contains (path, type) || match type with
      | .app (.app (.const ``Prod _) first) second =>
          go passed (path ++ [false]) first && go passed (path ++ [true]) second
      | _ => false

/-! Hypotheses that say what one variable of a claim ranges over, each as certify states it. -/

namespace Range

open CertiLean.EmitC (AdaptedHeader.isScalar)
open CertiLean.EmitC.Simulation (PartialApplicationSourceFunction)

/-- The values `value name` of the names of a table have the types of their declarations. -/
def Table (table : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → CertiLean.Runtime.Value) :
    Prop :=
  ∀ entry ∈ table, GeneratedValueType (value entry.1) entry.2.1

/-- The same for the once cells of a table, in the record of the static values. -/
def Cells {program : CheckedProgram} (targets : List (OnceTarget program)) (statics : List (Name × Clight.Ident))
    (value : Name → SourceValue) : Prop :=
  ∀ target ∈ targets, GeneratedValueType ((StaticValues.mk statics value).value target.name)
    (.const target.typeName [])

/-- The code map gives each function the pointer of its symbol. -/
def Code (program : CheckedProgram) (context : CertiLean.EmitC.Direct.Context) (code : Name → Value) : Prop :=
  CodePointers program context code

/-- `Code` as the older closure routes state it. -/
def Symbols (program : CheckedProgram) (runtime : Interface) (context : CertiLean.EmitC.Direct.Context)
    (code : Name → Value) : Prop :=
  ∀ {f : Name} {info : CertiLean.EmitC.Direct.FunctionInfo}
    (source : PartialApplicationSourceFunction context CertiLean.EmitC.LP64ClightContext.context f info) block,
    (clightModel program runtime).findSymbol source.identifier = some block →
      code f = .pointer block Offset.zero

/-- The runtime has the contracts of the layer. -/
def Contracts (ghost : MpzGhost) (runtime : Interface) : Prop := ContractLayer.Includes runtime ghost

/-- The runtime has the contract of `lean_is_scalar`. -/
def ScalarTest (runtime : Interface) : Prop := IsScalarRuntimeLayer.Includes runtime

/-- The base runtime of a claim of the counted route has what the claim asks for. There is one for every list of contracts
(`EndToEnd.RouteRuntime.least`), and the scope of the claim names them (`CountedRuntime.plainScope`). -/
def Base (program : CheckedProgram) (externs : CertiLean.Source.Model.Externs) (asked : List Contract.Entry)
    (base : MpzGhost → Interface) : Prop :=
  CertiLean.EndToEnd.RouteRuntime program base externs asked

/-- Two local names of the C function are different, as C asks of the names of its parameters and variables. -/
def Distinct (first second : Clight.Ident) : Prop := first ≠ second

/-- The runtime does not define `lean_is_scalar` itself. -/
def NoScalarTest (runtime : Interface) : Prop :=
  ∀ {arguments memory trace result finalMemory},
    ¬ runtime.externalCall AdaptedHeader.isScalar arguments memory trace result finalMemory

end Range

/-! The hypotheses of the claim of a body that starts with an object once read whose initializer reads placed statics
(`Once.addObjectStaticClaim`). -/

namespace StaticRead

/-- The value that the claim gives the closed term has its IR type. -/
def Typed (value : Name → CertiLean.Runtime.Value) (name : Name) (type : Expr) : Prop :=
  GeneratedValueType (value name) type

/-- It is an object. -/
def Stored (value : Name → CertiLean.Runtime.Value) (name : Name) : Prop := (value name).IsObject

/-- Each static that the initializer reads holds a tagged scalar, and has another name than the initializer `own`. -/
def Tagged (statics : List (Name × Clight.Ident)) (value : Name → SourceValue) (names : List Name) (own : Name) : Prop :=
  ∀ name, name ∈ names →
    (∃ payload, ({ pointers := statics, value } : StaticValues).stored name = some (.tagged payload)) ∧ own ≠ name

end StaticRead

/-- The positions of the hypotheses that the premises "typed", "stored" and "tagged" of such a claim name (`claimForm?`),
among the types `binders` of the binders of a statement with the conclusion `conclusion`: the first one of each kind, the
first two about the value that the conclusion has for the name of one of its cells, the last one about the values of a
variable at names other than that of the initializer. -/
def staticReads (binders : Array Expr) (conclusion : Expr) : List Nat := Id.run do
  let conclusion := conclusion.consumeMData
  unless conclusion.isAppOf ``CertiLean.EndToEnd.OnceCellsCallRefinesWarm do return []
  let some statics := conclusion.getAppArgs[2]? | return []
  let .app (.app (.const ``OnceStatics.mk _) cells) value := statics.consumeMData | return []
  let ofRead (arguments : Array Expr) : Bool :=
    arguments[0]? == some value && arguments[1]?.any fun name => (cells.find? (· == name)).isSome
  let ofStatics (arguments : Array Expr) : Bool :=
    arguments[1]?.any (·.isBVar) && arguments[2]?.any fun names => (names.find? (some · == arguments[3]?)).isNone
  let first (template : Template) (holds : Array Expr → Bool) : Option Nat :=
    binders.zipIdx.findSome? fun (domain, position) => do
      -- The arguments below all the binders, as the conclusion is.
      let arguments := (← template.instance? domain).map (·.liftLooseBVars 0 (binders.size - position))
      if holds arguments then some position else none
  return [first (template% StaticRead.Typed) ofRead, first (template% StaticRead.Stored) ofRead,
    first (template% StaticRead.Tagged) ofStatics].filterMap id

/-- What a hypothesis of `rangeForms` is about. -/
inductive RangeKind where
  /-- A table, which has to be closed. -/
  | table
  /-- Any other data. For each of them some value of the variable meets the hypothesis. -/
  | data
  /-- Contracts of the runtime. Some runtime has them all. -/
  | contracts
  /-- The name is different from another one. Any number of names can all be different. -/
  | names
  deriving BEq

/-- Whether one variable can meet several hypotheses of this kind. -/
def RangeKind.joint (kind : RangeKind) : Bool := kind matches .contracts | .names

/-- The hypotheses that only say what a variable of the claim ranges over, the last argument of each. -/
def rangeForms : List (Template × RangeKind) := [
  (template% Range.Table, .table), (template% Range.Cells, .table),
  (template% Range.Code, .data), (template% Range.Symbols, .data), (template% Range.NoScalarTest, .data),
  (template% Range.Contracts, .contracts), (template% Range.ScalarTest, .contracts),
  (template% Range.Base, .contracts),
  (template% Range.Distinct, .names)]

/-- The variable that the hypothesis `domain` of a claim gives a range (`rangeForms`), a de Bruijn index at
`domain`, and the kind of the range. The hypothesis is an instance of the template as a whole. The variable
is one of the claim and occurs nowhere else in the hypothesis, and a table has no variable of the claim.

That a table gives one name one type, and a type that has values, holds by how certify builds it: the tables
are those of the constants and once cells that the module declares. It is not checked here. -/
def rangeOf? (domain : Expr) : Option (Nat × RangeKind) :=
  rangeForms.findSome? fun (template, kind) => do
    let arguments ← template.instance? domain
    let .bvar index := arguments.back! | none
    guard (arguments.pop.all fun argument =>
      if kind == .table then !argument.hasLooseBVars else !argument.hasLooseBVar index)
    return (index, kind)

/-- Whether `domain` is the premise `System.Platform.numBits = 64` of a claim about a function with `@[extern]`, or of a
header row. Only the header route certifies such a function, and the field `headerRow` of its report states the premise
when a listed claim has it (`HeaderRow.ofClaims`). -/
def headerPlatform (env : Environment) (claim : Name) (domain : Expr) : Bool :=
  CertiLean.Tactic.Header.isPlatformPremise domain && (CertiLean.Tactic.Certify.isHeaderRow env claim ||
    (claimFunction? claim).any fun function => (getExternNameFor env `c function).isSome)

/-- The first words of the premise for a binder that the report has no text for. -/
def unlistedPremise : String := "another hypothesis of the claim: "

end CertiLeanCertify

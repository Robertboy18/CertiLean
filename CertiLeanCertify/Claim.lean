/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Header.Domain
import CertiLean.Source.Claim.ArrayCall

/-!
# The claims of certified functions, as certify reports them

certify reads what the report says of the claim of a certified function from the statement of its
principal theorem `f.certified.refines`, in the environment where it proved it, never from the
fragment or a route's name:
* `claimForm?`: the premises and the runtime scope of a claim, by the head of its statement, for
  every head that certify generates, and none for another head, which the report calls
  unclassified, never a claim without premises; `claimPremises` (the plain report's lines
  `  premise: ...`, the JSON field `premises`) and `claimScope` (the JSON field `level1Scope`) read
  it, with `warmPremises` for the caller premises of `EndToEnd.WarmCallRefines` and
  `Closing.WarmModuleCallRefinesAt`, `coveredPremises?` for the claims of the covered routes, and
  `claimCold?` with `coldClaimPremises` (and `premiseTermText`) for the cold claim of the once
  route, and `claimOnceInitial?` for its claim from the initial memory of the program;
* `arrayDomains`, at a claim of the array route (`claimArray`): the restrictions of the source
  steps of the `Array` calls (`Source.Model.ArrayOp.Step`), which the report prints as domains, not
  as premises: the source model has no step of `Array.push` on a shared or full array;
* `BridgeComparison` and `BridgeComparison.ofVerdict?`: how the C text of a certified function was
  compared with Lean's emitter: with `emitCForDecls` exactly, on its sections alone with the
  adapted declarations (`Recording.isCut`), or not at all, on the header route, which certifies
  the lean.h body of a header row before the record and bridge phases;
* `claimLines` and `claimFields`: the lines of the plain report under a certified function and the
  fields of its JSON report that state an unclassified claim, its premises, its domains and its
  bridge comparison when it is not exact;
* `claimLayouts`, with `layoutLines` and `layoutFields`: the layouts of the claimed locals of a
  claim of the covered route with reset blocks, read off the term `layoutsOf` of its statement,
  and the locals where its heap image holds no constructor cell that Lean allocates
  (`noCellLocals`; the scope `noCellScope`);
* `imageClaim`, `fromCallerClaim`, `parameterLayouts`, `parameterLines`, `parameterFields` and
  `parameterScope`: the layouts of the parameters of a function whose claim places its arguments by
  a heap image, from the compiler's mono phase, and the parameters where that image holds no
  constructor cell that Lean allocates (no new one, when the image follows the objects of a caller
  state, which may have scalar fields);
* `claimInitial`, `claimTiesStrings`, `claimTiesConstructors`, `claimRunsCases`, `claimTiesValues`
  and `claimRunsBody`: the claims of the ground route at the initial memory of the program, by the
  head of their statements, which the summary of the plain report lists by class.

These functions are text: they prove nothing, and no verdict reads them.
-/

open Lean Elab Meta
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify

namespace CertiLeanCertify

/-- Whether each binder of the type of the constant `head` is explicit, in order (none when `env`
does not define `head`). -/
def explicitBinders (env : Environment) (head : Name) : List Bool :=
  let rec go : Expr → List Bool
    | .forallE _ _ body info => info.isExplicit :: go body
    | _ => []
  ((env.find? head).map (go ·.type)).getD []

/-- The term `e` of a premise in short, under the binder names `names` of the statement
(innermost first), to the depth `depth`: a name literal as the name, a string literal quoted, a
numeral, a bound variable as its binder name (without macro scopes), `Eq` as `a = b`, membership
as `a ∈ s`, the components of a pair as `p.1` and `p.2`, a quantifier as `∀ x ∈ s, b` (over the
members of `s`), `∀ x, b` or `a → b` (when `b` does not depend on it), the application of a
constant as the last component of its name with its explicit arguments (the last component alone
when it has none), a constant alone as its name, and `_` past the depth or for any other term;
parenthesized when `argument` and an application with arguments shown, or a quantifier. -/
partial def premiseTermText (env : Environment) (names : List Name) (depth : Nat)
    (argument : Bool) (e : Expr) : String :=
  let e := e.consumeMData
  let paren (text : String) := if argument then s!"({text})" else text
  if let some name := e.name? then name.toString else
  match e with
  | .forallE name domain body _ =>
      let inner := premiseTermText env (name :: names) depth false body
      let binder := name.eraseMacroScopes
      if !body.hasLooseBVar 0 then
        paren s!"{premiseTermText env names depth false domain} → {inner}"
      else match domain.consumeMData, body.consumeMData with
        | _, .forallE _ member rest _ =>
            if member.consumeMData.isAppOfArity ``Membership.mem 5 &&
                member.consumeMData.appArg!.consumeMData == .bvar 0 && !rest.hasLooseBVar 0 then
              paren s!"∀ {binder} ∈ {premiseTermText env (name :: names) depth false
                member.consumeMData.appFn!.appArg!}, \
                {premiseTermText env (name :: name :: names) depth false rest}"
            else paren s!"∀ {binder}, {inner}"
        | _, _ => paren s!"∀ {binder}, {inner}"
  | _ =>
  match e.getAppFn.consumeMData, e.getAppArgs with
  | .const ``Membership.mem _, #[_, _, _, collection, element] =>
      paren s!"{premiseTermText env names depth false element} ∈ \
        {premiseTermText env names depth false collection}"
  | .const ``Prod.fst _, #[_, _, pair] => s!"{premiseTermText env names depth true pair}.1"
  | .const ``Prod.snd _, #[_, _, pair] => s!"{premiseTermText env names depth true pair}.2"
  | .bvar index, args =>
      let head := (names[index]?.map (·.eraseMacroScopes.toString)).getD "_"
      if args.isEmpty then head
      else paren (" ".intercalate
        (head :: (args.map (premiseTermText env names depth true)).toList))
  | .const ``Eq _, #[_, lhs, rhs] =>
      paren s!"{premiseTermText env names depth false lhs} = \
        {premiseTermText env names depth false rhs}"
  | .const head _, args =>
      if args.isEmpty then head.toString
      else if depth == 0 then "_"
      else
        let mask := explicitBinders env head
        let shown := (args.toList.zipIdx.filter fun (_, index) => mask[index]?.getD true).map (·.1)
        let last := match head with
          | .str _ last => last
          | _ => head.toString
        if shown.isEmpty then last
        else
          paren (" ".intercalate (last :: shown.map (premiseTermText env names (depth - 1) true)))
  | .lit (.strVal text), #[] => text.quote
  | .lit (.natVal n), #[] => toString n
  | _, _ => "_"

/-- The premises of the cold claim of the once route whose statement is `type`
(`Tactic.Certify.Once.refinesColdClaim`), read off the statement: the premise
`OnceStatics.ColdOrWarm caller` of its conclusion `OnceColdCallRefines` (the caller world holds
each once cell read cold or warm), then each hypothesis of the statement that no later part of it
depends on, as its binder name and its statement in short (`premiseTermText`, to depth 4). For
the statement of certify these are, at each read of a closed term `c` (the binder names numbered
from 1 when there are two reads or more), `typed: GeneratedValueType (value c) τ` (the value has
the IR type of the read), `initDefined: lookup … = some (function (internal initFunction))` (the
lowered program defines the initializer of `c` as `initFunction`) and `initRefines:
OnceInitRefines program initFunction (value c)`; the value map `value` and the
functions `initFunction` are the variables of the claim. Without `caller`, the first premise is
left out: at the claim from the initial memory of the program (`claimOnceInitial?`), where the
cells are cold or warm with no premise on the caller world. -/
def coldClaimPremises (env : Environment) (type : Expr) (caller : Bool := true) :
    Array String := Id.run do
  let mut premises := if caller then #["OnceStatics.ColdOrWarm caller"] else #[]
  let mut names : List Name := []
  let mut type := type.consumeMData
  repeat
    match type with
    | .forallE name domain body _ =>
        if !body.hasLooseBVar 0 then
          premises := premises.push s!"{name}: {premiseTermText env names 4 false domain}"
        names := name :: names
        type := body.consumeMData
    | _ => break
  return premises

/-- The premises that the caller premise `premise` of `EndToEnd.WarmCallRefines` or
`Closing.WarmModuleCallRefinesAt` states (a function of the reserved blocks, the allocation and
the memory of the caller world), one for each conjunct of its body, under its binders (`∀ member ∈
members, ...` as its body): `StaticValues.Placed caller`, `StaticValues.PlacedAt caller` and
`OnceStatics.Warm caller` for the conjuncts with these heads, the premises of the body of a
definition at another head constant (such as `Closing.TablesWarm`), unfolded at most `fuel` times,
`<head> caller` for a conjunct with another head constant `<head>`, and `premise caller` for a
conjunct without one. -/
def warmPremises (env : Environment) : Nat → Expr → Array String
  | fuel, .lam _ _ body _ => warmPremises env fuel body
  | fuel, .forallE _ _ body _ => warmPremises env fuel body
  | fuel, .mdata _ body => warmPremises env fuel body
  | fuel, .app (.app (.const ``And _) left) right =>
      warmPremises env fuel left ++ warmPremises env fuel right
  | fuel, conjunct =>
      match conjunct.getAppFn.constName? with
      | some ``CertiLean.CompCert.V318.Concrete.Runtime.StaticValues.Placed =>
          #["StaticValues.Placed caller"]
      | some ``CertiLean.CompCert.V318.Concrete.Runtime.StaticValues.PlacedAt =>
          #["StaticValues.PlacedAt caller"]
      | some ``CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.Warm =>
          #["OnceStatics.Warm caller"]
      | some name =>
          match fuel, env.find? name with
          | fuel + 1, some (.defnInfo info) =>
              warmPremises env fuel ((info.value.instantiateLevelParams info.levelParams
                conjunct.getAppFn.constLevels!).beta conjunct.getAppArgs)
          | _, _ => #[s!"{name} caller"]
      | none => #["premise caller"]

/-- The last conjunct of `e`: `e` itself unless it is a conjunction `a ∧ b`, then the last
conjunct of `b`. -/
partial def lastConjunct (e : Expr) : Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then lastConjunct e.appArg! else e

/-- The runtime scope of the claim of the covered route (`coveredPremises?`, `claimForm?`): its
arguments are those that a heap image places (`ImageArguments`), whose objects are constructor
objects without a `size_t` field or a scalar byte (`ConstructorImage.info`), so at a parameter
whose every layout has a scalar area the claim takes only tagged values. -/
def coveredScope : String :=
  "the inline-closure header from callers whose arguments a heap image places (constructor \
    objects with no size_t field and no scalar byte) and whose owned arguments are \
    ImageUnshared: no object shared between them or with the fields of the heap image, one thread"

/-- The runtime scope of `CoveredEntryRefinesWarmFrom` (`coveredPremises?`, `claimForm?`): the
heap image places new objects, constructor objects without a `size_t` field or a scalar byte,
after the objects of a caller state, which are uncounted and may have scalar fields. -/
def coveredFromScope : String :=
  "the inline-closure header from callers whose arguments a heap image places after the \
    uncounted objects of a caller state (new constructor objects with no size_t field and no \
    scalar byte; the caller's objects may have scalar fields) and whose owned arguments are \
    ImageUnshared: no image object shared between them or with the fields of the heap image, one \
    thread"

/-- The runtime scope of the claim of the read routes `ReadCallRefines` (`coveredPremises?`,
`claimForm?`). -/
def readScope : String :=
  "the inline-closure header from every caller source state where the owned arguments and a \
    frame have the ownership invariant Entry, one thread"

open CertiLean.Simulation.Concrete.Heap (ConstructorLayout)

/-- The layouts that the term `layoutsOf` of a claim of the covered route with reset blocks gives,
through the definition of `env` that it names: for the form
`fun localId => cond (localId == FVarId.mk n₁) (some l₁) (… none)` of
`CoveredJoinsRoute.layoutsOfE`, each local `nᵢ` with its constructor layouts `lᵢ`, in order; none
for another term. -/
partial def claimedLayouts? (env : Environment) (layoutsOf : Expr) :
    Option (Array (Name × List ConstructorLayout)) :=
  match layoutsOf.consumeMData with
  | .const name _ =>
      match env.find? name with
      | some (.defnInfo info) => claimedLayouts? env info.value
      | _ => none
  | .lam _ _ body _ => chain body #[]
  | _ => none
where
  /-- The locals and layouts of the `cond` chain `e`, after those of `found`. -/
  chain (e : Expr) (found : Array (Name × List ConstructorLayout)) :
      Option (Array (Name × List ConstructorLayout)) := do
    let e := e.consumeMData
    if e.isAppOfArity ``Option.none 1 then return found
    guard (e.isAppOfArity ``cond 4)
    let test := e.getArg! 1 |>.consumeMData
    guard (test.isAppOfArity ``BEq.beq 4)
    let localE := test.appArg!.consumeMData
    guard (localE.isAppOfArity ``FVarId.mk 1)
    let localName ← localE.appArg!.consumeMData.name?
    let someE := e.getArg! 2 |>.consumeMData
    guard (someE.isAppOfArity ``Option.some 2)
    let (_, elements) ← someE.appArg!.consumeMData.listLit?
    let layouts ← elements.mapM fun element => do
      let element := element.consumeMData
      guard (element.isAppOfArity ``CertiLean.Simulation.Concrete.Heap.ConstructorLayout.mk 4)
      let fields ← element.getAppArgs.toList.mapM fun field =>
        field.consumeMData.nat? <|> field.consumeMData.rawNatLit?
      let [tag, objectFields, usizeFields, scalarBytes] := fields | none
      return { tag, objectFields, usizeFields, scalarBytes : ConstructorLayout }
    chain (e.getArg! 3) (found.push (localName, layouts))

/-- The layouts that the claim of the covered route with reset blocks whose statement is `type`
states: at the head `CoveredJoinsEntryRefines` after the leading binders, those of its argument
`layoutsOf` (the ninth of ten, before the field layouts `fieldLayoutsOf`), at the head
`CoveredScalarJoinsEntryRefines` those of its last argument `layoutsOf` (`claimedLayouts?`); none
for another statement. -/
def joinsLayouts? (env : Environment) (type : Expr) :
    Option (Array (Name × List ConstructorLayout)) :=
  let head := type.consumeMData.getForallBody.consumeMData
  if head.isAppOfArity `CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsEntryRefines 10 then
    claimedLayouts? env (head.getArg! 8)
  else if head.isAppOfArity
      `CertiLean.CompCert.V318.Concrete.Runtime.CoveredScalarJoinsEntryRefines 9 then
    claimedLayouts? env head.appArg!
  else none

/-- Whether the claim of the covered route with reset blocks whose statement is `type` claims field
layouts: at the head `CoveredJoinsEntryRefines` after the leading binders, its last argument
`fieldLayoutsOf` is not the function `fun _ => none` that claims none. -/
def claimsFieldLayouts (type : Expr) : Bool :=
  let head := type.consumeMData.getForallBody.consumeMData
  head.isAppOfArity `CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsEntryRefines 10 &&
    match head.appArg!.consumeMData with
    | .lam _ _ body _ => !body.consumeMData.isAppOfArity ``Option.none 1
    | _ => true

/-- Whether `statement` is `types x = some l ∧ ∀ …, T.ctorIdx … ∈ l.map ConstructorLayout.tag`,
with the constant `types` named `typesName`, the local `x` named `localName`, the same list `l` on
both sides and the tag function `ctorIdx` of some type `T`. -/
def coversConstructors (typesName localName : Name) (statement : Expr) : Bool := Id.run do
  let statement := statement.consumeMData
  unless statement.isAppOfArity ``And 2 do return false
  let claim := (statement.getArg! 0).consumeMData
  let cover := (statement.getArg! 1).consumeMData.getForallBody.consumeMData
  unless claim.isAppOfArity ``Eq 3 && cover.isAppOfArity ``Membership.mem 5 do return false
  let lhs := (claim.getArg! 1).consumeMData
  let rhs := (claim.getArg! 2).consumeMData
  unless lhs.isAppOfArity typesName 1 && rhs.isAppOfArity ``Option.some 2 do return false
  let localE := lhs.appArg!.consumeMData
  unless localE.isAppOfArity ``FVarId.mk 1 && localE.appArg!.consumeMData.name? == some localName do
    return false
  let tags := (cover.getArg! 3).consumeMData
  let tagFunction := match (cover.getArg! 4).consumeMData.getAppFn.consumeMData.constName? with
    | some (.str _ "ctorIdx") => true
    | _ => false
  return tags.isAppOfArity ``List.map 4 &&
    (tags.getArg! 2).consumeMData.isConstOf ``ConstructorLayout.tag &&
    (tags.getArg! 3).consumeMData == rhs.appArg!.consumeMData && tagFunction

/-- Whether the type context `types` of a typed claim gives each local to which it gives layouts
the layouts of all the constructors of an inductive type: `types` is a definition `ns.types` of the
form that `claimedLayouts?` reads, and for its `i`-th local `x` the environment has the theorem
`ns.types_constructors_i` of the statement
`ns.types x = some l ∧ ∀ …, T.ctorIdx … ∈ l.map ConstructorLayout.tag` (`coversConstructors`),
which certify proves with the claim. The premise `ParametersRepresent types` of the claim is then
the typing of the arguments of those locals: every value of `T` has the tag of one of `l`. -/
def typeContextComplete (env : Environment) (types : Expr) : Bool := Id.run do
  let .const typesName _ := types.consumeMData | return false
  let some entries := claimedLayouts? env types | return false
  let mut position := 0
  for (localName, _) in entries do
    position := position + 1
    let some (.thmInfo info) :=
        env.find? (typesName.getPrefix ++ Name.mkSimple s!"types_constructors_{position}")
      | return false
    unless coversConstructors typesName localName info.type do return false
  return true

/-- The number of elements of the list literal `e` (`List.cons` and `List.nil`); none for another
term. -/
partial def listLength? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  if e.isAppOfArity ``List.nil 1 then some 0
  else if e.isAppOfArity ``List.cons 3 then (listLength? e.appArg!).map (· + 1)
  else none

/-- Whether the statement `statement` says that the type `type` of the type table `tableName` has
the layouts `l` of all the constructors of an inductive type: the form
`List.map Prod.fst (TypeTable.entries tableName type) = l ∧ ∀ …, T.ctorIdx … ∈ l.map
ConstructorLayout.tag`, with the same `l` on both sides and the tag function `ctorIdx` of some
type `T`. -/
def coversTableType (tableName : Name) (type : Nat) (statement : Expr) : Bool := Id.run do
  let statement := statement.consumeMData
  unless statement.isAppOfArity ``And 2 do return false
  let claim := (statement.getArg! 0).consumeMData
  let cover := (statement.getArg! 1).consumeMData.getForallBody.consumeMData
  unless claim.isAppOfArity ``Eq 3 && cover.isAppOfArity ``Membership.mem 5 do return false
  let lhs := (claim.getArg! 1).consumeMData
  let rhs := (claim.getArg! 2).consumeMData
  unless lhs.isAppOfArity ``List.map 4 &&
      (lhs.getArg! 2).consumeMData.getAppFn.consumeMData.isConstOf ``Prod.fst do
    return false
  let entries := (lhs.getArg! 3).consumeMData
  unless entries.isAppOfArity ``CertiLean.Simulation.Concrete.Heap.TypeTable.entries 2 &&
      (entries.getArg! 0).consumeMData.isConstOf tableName &&
      (entries.getArg! 1).consumeMData.nat? == some type do
    return false
  let tags := (cover.getArg! 3).consumeMData
  let tagFunction := match (cover.getArg! 4).consumeMData.getAppFn.consumeMData.constName? with
    | some (.str _ "ctorIdx") => true
    | _ => false
  return tags.isAppOfArity ``List.map 4 &&
    (tags.getArg! 2).consumeMData.isConstOf ``ConstructorLayout.tag &&
    (tags.getArg! 3).consumeMData == rhs && tagFunction

/-- Whether every type of the type table `table` of a typed claim has the layouts of all the
constructors of an inductive type: `table` is a definition `ns.table` whose value is a list literal,
and for its `i`-th type (from 1) the environment has the theorem `ns.table_constructors_i` of the
form that `coversTableType` reads, which certify proves with the claim. The premise
`ParametersOfTypes table types` of the claim is then the typing of the arguments of the parameters
of `types`: every value of the type `T` of their table type is a heap value whose tag is that of
one of the layouts of the type, and whose object fields at the positions of the type's children
are values of the children's types again. -/
def tableComplete (env : Environment) (table : Expr) : Bool := Id.run do
  let .const tableName _ := table.consumeMData | return false
  let some (.defnInfo tableInfo) := env.find? tableName | return false
  let some count := listLength? tableInfo.value | return false
  for type in [0:count] do
    let some (.thmInfo info) :=
        env.find? (tableName.getPrefix ++ Name.mkSimple s!"table_constructors_{type + 1}")
      | return false
    unless coversTableType tableName type info.type do return false
  return true

/-- Whether a heap image holds a constructor cell of one of the layouts `layouts` that Lean
allocates: a layout with an object field and no scalar area. The objects of a heap image have no
`size_t` field and no scalar byte (`ConstructorImage.info`), and Lean allocates no cell for a
constructor without fields (it boxes its tag). -/
def imageHoldsCell (layouts : List ConstructorLayout) : Bool :=
  layouts.any fun layout =>
    layout.objectFields != 0 && layout.usizeFields == 0 && layout.scalarBytes == 0

/-- Whether the layout `layout` has a field: an object field, a `size_t` field or a scalar byte. -/
def hasField (layout : ConstructorLayout) : Bool :=
  layout.objectFields != 0 || layout.usizeFields != 0 || layout.scalarBytes != 0

/-- The locals of the layouts `layouts` of a claim (`joinsLayouts?`) or of the parameters of a
function (`parameterLayouts`) with a layout with a field (`hasField`) at which the heap image holds
no constructor cell that Lean allocates (`imageHoldsCell`): there the claim covers no call on a
constructor object of the local's type, such as a structure with a `Bool` field. -/
def noCellLocals (layouts : Array (Name × List ConstructorLayout)) :
    Array Name :=
  (layouts.filter fun (_, layouts) => layouts.any hasField && !imageHoldsCell layouts).map (·.1)

/-- The runtime scope of a claim of the covered route with reset blocks whose heap image holds no
constructor cell that Lean allocates at the locals `cells` (`noCellLocals`): `coveredScope`, and
that the claim covers no call on a constructor object of their types. -/
def noCellScope (cells : Array Name) : String :=
  let names := ", ".intercalate (cells.toList.map toString)
  s!"{coveredScope}; at {names} the heap image holds no \
    constructor cell that Lean allocates (every layout with a field has a scalar area there): \
    the claim covers no call on a constructor object there"

/-- The premises and the runtime scope of the claim of the covered route whose statement is
`type` (`Tactic.Certify.CoveredRoute`, `Tactic.Certify.CoveredReadRoute`), none for another
statement. First, under the leading binders of `type`, each hypothesis that no later part of it
depends on, as its statement in short (`premiseTermText`, to depth 1), after its binder name when
the statement names it; then, at the head after the binders: `ImageUnshared entry` and
`TaggedBelow32 entry` at `CoveredCasesEntryRefines`, the claim of a body that begins with object
`cases`; these and `ObjectShape.Holds layoutsOf entry` (the argument at each parameter that
`layoutsOf` gives layouts is a tagged value below `2 ^ 32` or a constructor object of one of them)
at `CoveredJoinsEntryRefines`, the claim of a body whose object `cases` arms may declare reset
blocks, with `ObjectShape.Holds fieldLayoutsOf entry` (the argument at each parameter that
`fieldLayoutsOf` gives field positions is an object whose fields there are constructor objects of
those layouts) when it claims field layouts (`claimsFieldLayouts`), at `noCellScope` when its heap
image holds no constructor cell that Lean allocates at a claimed local (`noCellLocals`); these and
`ScalarHeapReady entry` (the world of the boundary relates the scalar fields of the source heap to
the placed memory at the entry) at `CoveredScalarJoinsEntryRefines`, the claim of such a body with
scalar field reads before its join points, at the same scope;
at an existential over a counted signature whose body is a conjunction, `ImageUnshared
entry` when the conjunction ends in `CoveredEntryRefines`, `ImageUnshared entry` then the conjuncts
of its caller premise (its first explicit argument, `warmPremises`: `StaticValues.PlacedAt caller`
and `OnceStatics.Warm caller` at `Closing.TablesWarm`) when it ends in `CoveredEntryRefinesWarm`
or in `CoveredEntryRefinesWarmFrom` (the claim after every caller state whose objects are
uncounted, which gives `CoveredEntryRefinesWarm` at the empty caller state,
`CoveredEntryRefinesWarmFrom.coveredEntryRefinesWarm`, so it is reported as that claim), all at
`coveredScope` but the last at `coveredFromScope`; and when it ends in `ReadCallRefines persistent
above`, the claim of the
read routes (`CoveredCallAbove`), at `readScope`: `Persistent statics entry` when `persistent` is
`true` (the value of every static of the table is persistent at the source state; nothing when
`false`, none when it is not a literal), `Invariant.Entry entry` (the owned arguments and a frame
satisfy the ownership invariant `Entry` at the source state), `ChildrenPresent entry`,
`CascadeHeap entry`, `ArgumentsAllocated entry` (the heap address of every argument holds an
object), `ParametersTyped entry`, `CountsReady entry` and the conjuncts of `above`
(`warmPremises`). For the claim of the covered read route the first premise is `∀ entry ∈ cells
_, GeneratedValueType (value entry.1) entry.2.1`: the value map `value` of the statics, the
variable of the claim, gives each once cell of the call table a value of its IR type. -/
def coveredPremises? (env : Environment) (type : Expr) : Option (Array String × String) :=
    Id.run do
  let mut premises : Array String := #[]
  let mut names : List Name := []
  let mut type := type.consumeMData
  repeat
    match type with
    | .forallE name domain body _ =>
        if !body.hasLooseBVar 0 then
          let text := premiseTermText env names 1 false domain
          premises := premises.push
            (if name.isAnonymous || name.hasMacroScopes then text else s!"{name}: {text}")
        names := name :: names
        type := body.consumeMData
    | _ => break
  if type.getAppFn.isConstOf
      `CertiLean.CompCert.V318.Concrete.Runtime.CoveredCasesEntryRefines then
    return some (premises ++ #["ImageUnshared entry", "TaggedBelow32 entry"], coveredScope)
  let scalarJoins := type.getAppFn.isConstOf
    `CertiLean.CompCert.V318.Concrete.Runtime.CoveredScalarJoinsEntryRefines
  if scalarJoins || type.getAppFn.isConstOf
      `CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsEntryRefines then
    let cells := noCellLocals ((joinsLayouts? env type).getD #[])
    let scalar := if scalarJoins then #["ScalarHeapReady entry"] else #[]
    let fields := if claimsFieldLayouts type then #["ObjectShape.Holds fieldLayoutsOf entry"]
      else #[]
    return some (premises ++ #["ImageUnshared entry", "TaggedBelow32 entry",
      "ObjectShape.Holds layoutsOf entry"] ++ fields ++ scalar,
      if cells.isEmpty then coveredScope else noCellScope cells)
  if !type.isAppOfArity ``Exists 2 then return none
  let .lam _ _ body _ := type.appArg!.consumeMData | return none
  let last := (lastConjunct body).consumeMData
  let shown (head : Name) : List Expr :=
    let mask := explicitBinders env head
    (last.getAppArgs.toList.zipIdx.filter fun (_, index) => mask[index]?.getD true).map (·.1)
  let warm := `CertiLean.CompCert.V318.Concrete.Runtime.CoveredEntryRefinesWarm
  let read := `CertiLean.CompCert.V318.Concrete.Runtime.ReadCallRefines
  if last.getAppFn.isConstOf `CertiLean.CompCert.V318.Concrete.Runtime.CoveredEntryRefines then
    return some (premises.push "ImageUnshared entry", coveredScope)
  let warmFrom := `CertiLean.CompCert.V318.Concrete.Runtime.CoveredEntryRefinesWarmFrom
  if last.getAppFn.isConstOf warmFrom then
    let some above := (shown warmFrom)[0]? | return none
    return some (premises.push "ImageUnshared entry" ++ warmPremises env 4 above,
      coveredFromScope)
  if last.getAppFn.isConstOf warm then
    let some above := (shown warm)[0]? | return none
    return some (premises.push "ImageUnshared entry" ++ warmPremises env 4 above, coveredScope)
  if !last.getAppFn.isConstOf read then return none
  let some persistent := (shown read)[0]? | return none
  let some above := (shown read)[1]? | return none
  let persistent := persistent.consumeMData
  if !(persistent.isConstOf ``Bool.true || persistent.isConstOf ``Bool.false) then return none
  let statics := if persistent.isConstOf ``Bool.true then #["Persistent statics entry"] else #[]
  return some (premises ++ statics ++ #["Invariant.Entry entry", "ChildrenPresent entry",
      "CascadeHeap entry", "ArgumentsAllocated entry", "ParametersTyped entry",
      "CountsReady entry"] ++ warmPremises env 4 above, readScope)

/-- The cold claim of the certified function whose refinement theorem is `refines`, with the
premises of its statement (`coldClaimPremises`): the theorem `refines_cold` next to it when its
statement is `CertiLean.EndToEnd.OnceColdCallRefines` (the once route, at the chain of scalar
once reads of distinct closed terms at the head of the body when no once read follows it,
`Tactic.Certify.Once.refinesColdClaim`), and none otherwise. -/
def claimCold? (env : Environment) (refines : Name) : Option (Name × Array String) :=
  let cold := refines.getPrefix ++ `refines_cold
  match env.find? cold with
  | some info =>
      if info.type.consumeMData.getForallBody.consumeMData.getAppFn.constName? ==
          some `CertiLean.EndToEnd.OnceColdCallRefines then
        some (cold, coldClaimPremises env info.type)
      else none
  | none => none

/-- The claim from the initial memory of the program of the certified function whose refinement
theorem is `refines`, with the premises of its statement (`coldClaimPremises` without the caller
premise): the theorem `refines_initial` next to it when its statement is
`CertiLean.EndToEnd.OnceInitialRefines` (the once route, after the cold claim `refines_cold`,
`Tactic.Certify.Once.addInitialClaim`), and none otherwise. -/
def claimOnceInitial? (env : Environment) (refines : Name) : Option (Name × Array String) :=
  let initial := refines.getPrefix ++ `refines_initial
  match env.find? initial with
  | some info =>
      if info.type.consumeMData.getForallBody.consumeMData.getAppFn.constName? ==
          some `CertiLean.EndToEnd.OnceInitialRefines then
        some (initial, coldClaimPremises env info.type (caller := false))
      else none
  | none => none

/-- Whether the claim of the certified function whose refinement theorem is `refines` ties the
values of its ground statics: `GroundStringInitialRefines` or `GroundStringInitialRuns`, at whose
source state the address of each static holds the ground string object of the string its
declaration denotes. -/
def claimTiesStrings (env : Environment) (refines : Name) : Bool :=
  match env.find? refines with
  | some info => [some `CertiLean.EndToEnd.GroundStringInitialRefines,
      some `CertiLean.EndToEnd.GroundStringInitialRuns].contains
        info.type.consumeMData.getAppFn.constName?
  | none => false

/-- Whether the claim of the certified function whose refinement theorem is `refines` ties the
constructor objects of its ground statics: `GroundConstructorInitialRefines` or
`GroundConstructorInitialRuns`, at whose source state the address of each static holds an
uncounted constructor object with boxed object fields that the block of that address represents
(for the second, the object of the constructor literal of its declaration). -/
def claimTiesConstructors (env : Environment) (refines : Name) : Bool :=
  match env.find? refines with
  | some info => [some `CertiLean.EndToEnd.GroundConstructorInitialRefines,
      some `CertiLean.EndToEnd.GroundConstructorInitialRuns].contains
        info.type.consumeMData.getAppFn.constName?
  | none => false

/-- Whether the claim of the certified function whose refinement theorem is `refines` identifies
the constructor objects of its ground statics with the constructor literals of their declarations
and proves the run of a body that selects an arm by the tag of a parameter and returns a static:
`GroundConstructorInitialRuns`. -/
def claimRunsCases (env : Environment) (refines : Name) : Bool :=
  match env.find? refines with
  | some info => info.type.consumeMData.getAppFn.constName? ==
      some `CertiLean.EndToEnd.GroundConstructorInitialRuns
  | none => false

/-- Whether the claim of the certified function whose refinement theorem is `refines` is the claim
of the ground route from the initial memory at string and constructor statics whose constructor
fields may be the addresses of other statics of the table: `GroundValueConstructorInitialRuns`. -/
def claimTiesValues (env : Environment) (refines : Name) : Bool :=
  match env.find? refines with
  | some info => info.type.consumeMData.getAppFn.constName? ==
      some `CertiLean.EndToEnd.GroundValueConstructorInitialRuns
  | none => false

/-- Whether the claim of the certified function whose refinement theorem is `refines` proves the
run of its body: `GroundStringInitialRuns`, of a body that reads a static and returns it. -/
def claimRunsBody (env : Environment) (refines : Name) : Bool :=
  match env.find? refines with
  | some info => info.type.consumeMData.getAppFn.constName? ==
      some `CertiLean.EndToEnd.GroundStringInitialRuns
  | none => false

/-- Whether the claim of the certified function whose refinement theorem is `refines` is
`GroundInitialRefines`, the refinement of the ground route at the initial memory of the program,
from every source state in `AllocationStateRelation` with the initial world, one of which holds an
uncounted object at the address of each static. The summary of the report lists a function under
that claim by this head of its statement, not by the absence of premises. -/
def claimInitial (env : Environment) (refines : Name) : Bool :=
  match env.find? refines with
  | some info => info.type.consumeMData.getAppFn.constName? ==
      some `CertiLean.EndToEnd.GroundInitialRefines
  | none => false

/-- The runtime scope of `EndToEnd.NatArithCallRefines` (`claimScope`). -/
def natArithScope : String :=
  "EndToEnd.dispatcher with the assumed big-number contracts and the Nat arithmetic contracts"

/-- The runtime scope of `EndToEnd.NatCallRefines` (`claimScope`). -/
def natCallScope : String :=
  "EndToEnd.natCallRuntime with the assumed big-number contracts and the contracts of the \
    exported Nat runtime functions, under the MPZ tie at every ghost of the route"

/-- The runtime scope of `EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines`
(`claimScope`). -/
def natArithCallScope : String :=
  "EndToEnd.dispatcher with the assumed big-number contracts, the Nat arithmetic contracts and \
    the contracts of the exported Nat runtime functions"

/-- The runtime scope of `EndToEnd.HeaderNatArithCallRefines` (`claimScope`). -/
def headerNatArithScope : String :=
  "generated-main data runtime with the assumed big-number contracts and the Nat arithmetic \
    contracts"

/-- The premises of `EndToEnd.ArrayCallRefines` on the caller world (`claimPremises`): the array
tie, and the string and thunk ties only in a program that defines the C function of an operation on
strings or thunks (`ArrayCall.StringsDefined`; the tie of the array route `ArrayCall.RouteTie`). -/
def arrayPremises : Array String :=
  #["ArrayCall.ArrayTie caller", "StringCall.StringTie caller if ArrayCall.StringsDefined program",
    "ThunkCall.ThunkTie caller if ArrayCall.StringsDefined program"]

/-- The scope of the caller world and of the source runs of `EndToEnd.ArrayCallRefines` after its
runtime (`arrayScope`): from callers under the array tie, and the string and thunk ties in a
program with a `String` or `Thunk` extern (`arrayPremises`), over source runs whose pushes write in
place (the domain of `Array.push`, `arrayDomains`). -/
def arrayTieScope : String :=
  "under the array tie, and the string and thunk ties where a String or Thunk extern is defined, \
    at in-place pushes only"

/-- The premise of `EndToEnd.CountedContractArrayModuleCallRefines` on the caller world beside its
counts (`claimPremises`): the read tie, the tie of the array route at the uncounted count, with the
string and thunk ties only in a program that defines the C function of an operation on strings or
thunks. -/
def readPremise : String :=
  "ArrayCall.ReadTie caller (with the string and thunk ties if ArrayCall.StringsDefined program)"

/-- The runtime scope of `EndToEnd.ArrayCallRefines` (`claimScope`): the runtime with the
contracts of the `Array`, `String` and `Thunk` calls, then `arrayTieScope`. -/
def arrayScope : String :=
  s!"EndToEnd.dispatcher with the assumed Array, String and Thunk contracts, {arrayTieScope}"

/-- The runtime scope of `EndToEnd.ArrayContractCallRefines` (`claimScope`): the runtime with the
big-number contracts, the contracts of the Nat arithmetic and the contracts of the `Array`,
`String` and `Thunk` calls, then `arrayTieScope`. -/
def contractArrayScope : String :=
  "EndToEnd.dispatcher with the assumed big-number, Nat arithmetic, Array, String and Thunk \
    contracts, " ++ arrayTieScope

/-- The runtime scope of `EndToEnd.HeaderArrayContractCallRefines` (`claimScope`): the contracts of
`contractArrayScope` over the data runtime at the identifiers of the generated main, then
`arrayTieScope`. -/
def headerContractArrayScope : String :=
  "generated-main data runtime with the assumed big-number, Nat arithmetic, Array, String and \
    Thunk contracts, " ++ arrayTieScope

/-- Whether the claim of the certified function whose refinement theorem is `refines` is, after its
leading quantifiers, `ArrayCallRefines`, `CountedArrayCallRefines`, their module forms
`ArrayModuleCallRefines` and `CountedArrayModuleCallRefines`, `ArrayContractCallRefines`,
`HeaderArrayContractCallRefines`, `CountedContractArrayModuleCallRefines` and
`HeaderCountedContractArrayModuleCallRefines` (the contract routes at the reads of the table) or the
claims at statics `ArrayGroundCallRefines` and `ArrayStaticCallRefines` and from the initial memory
`ArrayGroundStringInitialRuns` and `ArrayGroundValueInitialRuns`, the refinements whose source
model has the steps of the `Array` calls (`Source.Model.ArrayOp.Step`). -/
def claimArray (env : Environment) (refines : Name) : Bool :=
  match env.find? refines with
  | some info => [some `CertiLean.EndToEnd.ArrayCallRefines,
      some `CertiLean.EndToEnd.CountedArrayCallRefines,
      some `CertiLean.EndToEnd.ArrayModuleCallRefines,
      some `CertiLean.EndToEnd.CountedArrayModuleCallRefines,
      some `CertiLean.EndToEnd.ArrayContractCallRefines,
      some `CertiLean.EndToEnd.HeaderArrayContractCallRefines,
      some `CertiLean.EndToEnd.CountedContractArrayModuleCallRefines,
      some `CertiLean.EndToEnd.HeaderCountedContractArrayModuleCallRefines,
      some `CertiLean.EndToEnd.ArrayGroundCallRefines,
      some `CertiLean.EndToEnd.ArrayStaticCallRefines,
      some `CertiLean.EndToEnd.ArrayGroundStringInitialRuns,
      some `CertiLean.EndToEnd.ArrayGroundValueInitialRuns].contains
        info.type.consumeMData.getForallBody.consumeMData.getAppFn.constName?
  | none => false

/-- `k` at the body of the existentials of `e` (`Exists`), each bound as a local of its binder
name. -/
partial def underExists (e : Expr) (k : Expr → MetaM α) : MetaM α :=
  match e.consumeMData with
  | .app (.app (.const ``Exists _) _) (.lam name type body _) =>
      withLocalDeclD name type fun x => underExists (body.instantiate1 x) k
  | e => k e

/-- The conditions of the proposition `e` that name none of the locals `outputs`, as propositions in
the context of `e`: `e` itself if it names none of them; the conditions of both sides of a
conjunction, left to right; for `∃ x : T, b`, with `T` free of `outputs`, the conditions of `b`
under the existential, with the binder `x` kept when they name it (`∃ x : T, c₁ ∧ … ∧ cₙ`) and
dropped when they do not, where a binder that is a proof adds its proposition `T` itself first
(the report prints no binder type); and for
a disjunction, the disjunction of the conditions of its two sides, none when one side has none.
None for any other proposition that names one of `outputs`. -/
partial def inputConditions (outputs : Array FVarId) (e : Expr) : MetaM (Array Expr) := do
  let e := e.consumeMData
  let names (e : Expr) := outputs.any e.containsFVar
  let all (cs : Array Expr) : Expr :=
    cs.pop.foldr (fun c rest => mkApp2 (mkConst ``And) c rest) cs.back!
  if !names e then return #[e]
  if let some (left, right) := e.and? then
    return (← inputConditions outputs left) ++ (← inputConditions outputs right)
  if let some (left, right) := e.app2? ``Or then
    let left ← inputConditions outputs left
    let right ← inputConditions outputs right
    if left.isEmpty || right.isEmpty then return #[]
    return #[mkApp2 (mkConst ``Or) (all left) (all right)]
  match e with
  | .app (.app (.const ``Exists _) type) (.lam name _ body _) =>
      if names type then return #[]
      withLocalDeclD name type fun x => do
        let inner ← inputConditions outputs (body.instantiate1 x)
        let proof := if (← isProp type) then #[type] else #[]
        if inner.isEmpty then return proof
        if inner.any (·.containsFVar x.fvarId!) then
          return proof.push (← mkAppM ``Exists #[← mkLambdaFVars #[x] (all inner)])
        return proof ++ inner
  | _ => return #[]

/-- The domains of the source steps of the `Array` calls `names` on the array route: for each
operation of `Source.Model.ArrayOp` whose Lean constant is in `names`, its source step
`ArrayOp.Step` at the arguments `arguments`, the state `state`, the state after the call `after`
and the result `result`, unfolded, and, under its leading existentials, the conditions that name neither `after` nor `result`
(`inputConditions`: the shape of the argument list first, and the conditions nested under a later
existential or a disjunction with their binders), with the
abbreviations of the source model unfolded (`Header.sourceAbbreviation`), as the text
`name: c₁ ∧ … ∧ cₙ (ArrayOp.Step)`; none for an operation with no such conjunct. The source model
has no step of the operation where they fail, so the claim says nothing about the runs that call
it there: `Array.push` steps only on an array object with the single-threaded count one and a
free slot (`size < capacity`), the branch of `lean_array_push` that writes in place, and a push
on a shared or full array, which copies or grows it in C, has no source step; and
`String.Pos.Raw.get'` only at a valid position that is not the end, a condition nested under the
existential of its proof. -/
def arrayDomains (names : Array Name) : MetaM (Array String) := do
  let env ← getEnv
  let some (.inductInfo table) := env.find? ``CertiLean.Source.Model.ArrayOp | return #[]
  let mut domains := #[]
  for constructor in table.ctors do
    let name ← reduceEval (α := Name)
      (mkApp (mkConst ``CertiLean.Source.Model.ArrayOp.name) (mkConst constructor))
    unless names.contains name do continue
    let step := mkApp (mkConst ``CertiLean.Source.Model.ArrayOp.Step) (mkConst constructor)
    let texts ← forallTelescope (← inferType step) fun binders _ => do
      let [arguments, state, after, result] ← binders.toList.mapM inferType | return #[]
      withLocalDeclD `arguments arguments fun arguments =>
      withLocalDeclD `state state fun state =>
      withLocalDeclD `after after fun after =>
      withLocalDeclD `result result fun result => do
        let unfolded ← whnf (mkAppN step #[arguments, state, after, result])
        underExists unfolded fun body => do
          let mut texts := #[]
          for condition in ← inputConditions #[after.fvarId!, result.fvarId!] body do
            let shown ← ppExpr (← deltaExpand condition
              (CertiLean.Tactic.Header.sourceAbbreviation env))
            texts := texts.push s!"{shown}"
          return texts
    unless texts.isEmpty do
      domains := domains.push s!"{name}: {" ∧ ".intercalate texts.toList} (ArrayOp.Step)"
  return domains

/-- The runtime scope of `EndToEnd.IntArithCallRefines`, `IntArithOnceCallRefines`,
`IntArithModuleCallRefines` and `IntArithOnceModuleCallRefines` (`claimForm?`). -/
def intArithScope : String :=
  "EndToEnd.dispatcher with the assumed big-number contracts and the Int arithmetic contracts"

/-- The runtime scope of `EndToEnd.CountedNatAbsCallRefines` and
`EndToEnd.CountedDropsNatAbsTablesModuleCallRefines` (`claimForm?`). -/
def natAbsScope : String :=
  "EndToEnd.dispatcher with the assumed big-number contracts, the Int arithmetic contracts and \
    the contract of the slow path of Int.natAbs"

/-- The runtime scope of `EndToEnd.CountedDropsNatArithNatAbsTablesModuleCallRefines`
(`claimForm?`). -/
def natArithNatAbsScope : String :=
  "EndToEnd.dispatcher with the assumed big-number contracts, the Int arithmetic contracts, the \
    contract of the slow path of Int.natAbs and the Nat arithmetic contracts"

/-- The runtime scope of `EndToEnd.HeaderIntArithCallRefines` (`claimForm?`). -/
def headerIntArithScope : String :=
  "generated-main data runtime with the assumed big-number contracts and the Int arithmetic \
    contracts"

/-- The scope of the claim of a simple ground declaration (`ToClight.GroundRefines`): the static
object graph of its global in the initial memory of the program, and every run of its body in the
closed source semantics of the recording over the modeled externs. -/
def groundRefinesScope : String :=
  "the initial memory of the program and every run of the body in the closed source semantics of \
    the recording"

/-- What the report states of the claim of a certified function: the premises of its statement
(the plain report's lines `  premise: ...`, the JSON field `premises`) and its runtime scope (the
JSON field `level1Scope`). -/
structure ClaimForm where
  /-- The premises of the claim, as the report names them. -/
  premises : Array String
  /-- The runtime scope of the claim. -/
  scope : String

/--
The premises and the runtime scope of a claim whose statement is `type`, read from the head of the
statement after its leading binders, never from the fragment or a route's name, and none for a
head that certify does not classify (the report then says the claim is unclassified, never that
it has no premises). An entry is `head: premises; scope`, where `entry` names a premise of the
entry state of the call and `caller` one of the caller world, and `<runtime>` is the runtime
interface of the statement (`every runtime interface` when the theorem binds it,
`EndToEnd.dispatcher` at `dispatcher program`, else `runtime <head>`):
- `Refines`: none; every runtime interface. `ObjectRefines`: none;
  `IsScalarRuntimeLayer.extend without lean_is_scalar`.
- `CallRefines`, `ModuleCallRefines`: none; `EndToEnd.dispatcher`. `ModuleCallRefinesAt`,
  `Header.Inline.Computes`: none; `<runtime>`.
- `EntryCountedRefines`, `ModuleEntryCountedRefines`: `CountsReady entry` (the m_rc word of every
  object of the source heap encodes its count, `Heap.CountsReady 0`); `EndToEnd.dispatcher`.
  `ModuleEntryCountedRefinesAt`, `ModuleEntryCountedRefinesWith`: the same; `<runtime>`.
- `EntryCountedInitialRuns`, `ModuleEntryCountedInitialRunsWith` (a counted claim from the initial
  memory and the empty source heap): `empty source heap at the entry` (an object argument is then
  an address with no object); `EndToEnd.dispatcher`, respectively `<runtime>`, then `, from the
  initial memory and the empty source heap`. `ScalarEntry declaration claim` (every parameter has
  a scalar type, so the empty source heap restricts no argument) at such a claim: none; the scope
  of `claim`. The same at a claim of the contract route with drops from the initial memory and the
  empty source heap: `CountedDropsModuleInitialRuns`, `HeaderCountedDropsModuleInitialRuns`,
  `CountedDropsNatArithModuleInitialRuns`, `HeaderCountedDropsNatArithModuleInitialRuns` and
  `CountedDropsNatCallModuleInitialRuns`, at the scope of the claim from every caller below, then
  `, from the initial memory and the empty source heap`.
- `ShapedCallRefines`, `ShapedModuleCallRefines`: `ParametersShaped entry`;
  `FieldShapedCallRefines` also `ParametersClaimed entry`; `CountedShapedCallRefines`,
  `CountedShapedModuleCallRefines` also `CountsReady entry`; `ScalarShapedCallRefines` also
  `ParametersClaimed entry` and `ScalarHeapReady caller` (the caller memory relates the scalar
  and `size_t` areas of every constructor object of the source heap); `ScalarShapedCallRefinesWith`
  the same, and at `counted = true` also `CountsReady caller`; `<runtime>`.
- `TypedModuleCallRefines` (the typed claim of the shaped route): none when its type context
  gives each local the layouts of all the constructors of an inductive type
  (`typeContextComplete`), since its premise `ParametersRepresent` is then the typing of the
  arguments, which every argument of those types meets; otherwise `ParametersRepresent entry`;
  `<runtime>`. `CountedTypedCallRefines`, `CountedTypedModuleCallRefines` (the typed claims of
  the counted shaped route): the same, and `CountsReady entry`. `FieldTypedCallRefines`: the same,
  and `ParametersClaimed entry`; `ScalarTypedCallRefinesWith`: the same, `ParametersClaimed entry`,
  `ScalarHeapReady caller` and, at `counted = true`, `CountsReady caller`.
- `ArgumentsCountedRefines`: `ArgumentsReady entry`, `CountsReady entry`; `<runtime> from callers
  whose arguments are ArgumentsReady and whose memory is CountsReady at the headroom: uncounted
  objects and single-threaded constructors only, one thread`. `TaggedArgumentsCountedRefines` (a
  body of object `cases`): also `ConstructorsTagged entry` (every local and every object field of
  a constructor object of the entered frame holds a constructor value) and
  `ObjectTagDiscriminant arguments`; the same scope, of constructor values in such a frame.
- `StaticsCountedRefines`: `StaticValues.PlacedAt caller`, `CountedArgumentsReady entry`,
  `Persistent statics entry` (the value of every static is persistent), `CountsReady entry`;
  `<runtime>`. `TaggedStaticsCountedRefines` (a body of object `cases`): also
  `ConstructorsTagged entry` and `ObjectTagDiscriminant arguments`.
- `ModuleEntryClosureCountedRefinesWith`: `CountsReady entry`,
  `EmbeddedClosureHeapRelation caller` (the caller memory relates every closure object to its
  block, `ClosureCountedCallRun`); `ModuleEntryClosureOwnedRefines` also, first,
  `ArgumentsReady entry` (at the kept parameters) and `CountsFit entry`; `<runtime>`.
- `GroundCallRefines`: `GroundStatics.Placed caller`; `StaticCallRefines`:
  `StaticValues.Placed caller`; `StaticCallRefinesAt`: `StaticValues.PlacedAt caller` (the global
  of each static holds a value of the IR type of the signature of its name); `OnceCallRefines`:
  `OnceStatics.Warm caller`; `OnceInitialRefines` with no binder (the claim
  `f.certified.refines_initial_closed` of the once route, from the initial memory of the program,
  where the once cells read are cold or warm, at the stored values of its closed terms): none;
  `EndToEnd.onceColdDispatcher, from the initial memory of the program` (with binders, the claim
  `refines_initial` under the premises of its reads, which `claimOnceInitial?` reports: not
  classified); `WarmCallRefines`: the conjuncts of its caller premise
  (`warmPremises`); `WarmCountedRefines` (a body with nonpersistent increments): these and
  `CountsReady entry`; all `EndToEnd.dispatcher`. `WarmCountedRefinesAt`: those of
  `WarmCountedRefines`; `<runtime>`. `Closing.WarmModuleCallRefinesAt`: the conjuncts
  of its premise `warm` (`warmPremises`; `StaticValues.PlacedAt caller` and
  `OnceStatics.Warm caller` at `Closing.TablesWarm`); `<runtime>`.
  `Closing.WarmModuleCountedRefinesAt`: those of `Closing.WarmModuleCallRefinesAt` and
  `CountsReady entry`; `<runtime>`. `Closing.WarmModuleValueInitialRuns` (the claim of
  `Closing.WarmModuleCallRefinesAt` with no once cell, from the initial memory and the initial
  source state with the objects of the statics): none; `<runtime>, from the initial memory and the
  initial source state`.
- `GroundInitialRefines`, `GroundStringInitialRefines`, `GroundStringInitialRuns`,
  `GroundConstructorInitialRefines`, `GroundConstructorInitialRuns`,
  `GroundValueConstructorInitialRuns`: none (they prove the placement); `EndToEnd.dispatcher at
  the initial memory`.
- `ContractCallRefines`, `ContractModuleCallRefines`: none; `ContractOnceCallRefines`,
  `ContractOnceModuleCallRefines`: `OnceStatics.Warm caller`; `ContractTablesModuleCallRefines`:
  `StaticValues.PlacedAt caller` and `OnceStatics.Warm caller` (`Closing.TablesWarm`);
  `ContractTablesValueInitialRuns` (the same with no once cell, from the initial memory and the
  initial source state with the objects of the statics): none, with the contract scope followed by
  `, from the initial memory and the initial source state`; `CountedContractCallRefines` and its
  module form `CountedContractModuleCallRefines`: `CountsReady entry` (at the caller's own world the
  tie of its premise `WithCounts 0 (MpzTied ...)` holds, `MpzGhost.withCounts_withWord`);
  `CountedDropsModuleCallRefines`: `CountsReady entry` and `countedBigArguments caller arguments`
  (every heap argument at a parameter that the body drops or passes to a call of the module is a
  big number); `CountedDropsTablesModuleCallRefines`: `StaticValues.PlacedAt caller`,
  `OnceStatics.Warm caller` (`Closing.TablesWarm`), `CountsReady entry` and
  `countedBigArguments caller arguments`; `DeepSetsModuleCallRefines`: `CountsReady entry` and `DeepParams caller arguments`
  (every heap argument at a parameter of depth `0` in the claim's lists is a big number, and at a
  parameter of depth `k + 1` a constructor object whose heap fields have depth `k`); all
  `EndToEnd.dispatcher with the assumed big-number contracts`.
  `ContractCallRefinesTied`, `ContractModuleCallRefinesTied`: none; the same at
  `dispatcher program`, else `statement <head> at <runtime>`.
- `HeaderContractCallRefines`, `HeaderContractModuleCallRefines`: none;
  `HeaderContractOnceCallRefines`: `OnceStatics.Warm caller`;
  `HeaderCountedContractModuleCallRefines`: `CountsReady entry`;
  `HeaderCountedDropsModuleCallRefines`: `CountsReady entry` and
  `countedBigArguments caller arguments`; `HeaderDeepSetsModuleCallRefines`: `CountsReady entry` and
  `DeepParams caller arguments`; `CoveredContractCallRefines`:
  `CoveredFact entry` (the owned parameters are covered), `CountsReady caller`, its room for a
  new object `1 + (headroom + budget) < 2 ^ 31`, `MpzTied caller`
  (the ghost of the entry world and heap ties the caller memory);
  `HeaderContractShapedCallRefines` (a body with self calls in tail position):
  `ParametersShaped entry`, `CountsReady caller`, `MpzTied caller`;
  `HeaderContractTypedCallRefines` (its typed claim): `ParametersOfTypes entry` unless every type
  of its type table has the layouts of all the constructors of an inductive type
  (`tableComplete`), `CountsReady caller`, `MpzTied caller`; all
  `generated-main data runtime with the assumed big-number contracts`.
- `NatArithCallRefines`: none; `NatArithOnceModuleCallRefines`: `OnceStatics.Warm caller`;
  `CountedNatArithCallRefines` and its module form `CountedNatArithModuleCallRefines`:
  `CountsReady entry`; `Closing.Input.CountedDropsNatArithModuleCallRefines`: `CountsReady entry`
  and `countedBigArguments caller arguments`; `DeepSetsNatArithModuleCallRefines`:
  `CountsReady entry` and `DeepParams caller arguments`;
  `CountedDropsNatArithTablesModuleCallRefines`: `StaticValues.PlacedAt caller`,
  `OnceStatics.Warm caller` (`Closing.TablesWarm`), `CountsReady entry` and
  `countedBigArguments caller arguments`; all
  `natArithScope`. `Closing.Input.CountedDropsNatCallModuleCallRefines` (with the calls of the
  table of the exported `Nat` runtime functions): `CountsReady entry` and
  `countedBigArguments caller arguments`; `natArithCallScope`. `HeaderNatArithCallRefines`: none;
  `HeaderNatArithOnceModuleCallRefines`: `OnceStatics.Warm caller`;
  `HeaderCountedNatArithModuleCallRefines`: `CountsReady entry`;
  `HeaderCountedDropsNatArithModuleCallRefines`: `CountsReady entry` and
  `countedBigArguments caller arguments`; `HeaderDeepSetsNatArithModuleCallRefines`:
  `CountsReady entry` and `DeepParams caller arguments`; all
  `headerNatArithScope`.
  `CountedNatArithOnceModuleCallRefines` (`natArithScope`) and
  `HeaderCountedNatArithOnceModuleCallRefines` (`headerNatArithScope`): `OnceStatics.Warm caller`
  and `CountsReady entry`.
- `IntArithCallRefines`, `IntArithModuleCallRefines`: none; `IntArithOnceCallRefines`,
  `IntArithOnceModuleCallRefines`: `OnceStatics.Warm caller`; `CountedIntArithCallRefines`:
  `CountsReady entry`; `Closing.Input.CountedDropsIntArithModuleCallRefines`: `CountsReady entry`
  and `countedBigArguments caller arguments`; all `intArithScope`.
  `HeaderIntArithCallRefines`: none; `HeaderIntArithOnceCallRefines`: `OnceStatics.Warm caller`;
  both `headerIntArithScope`. `CountedNatAbsCallRefines`: `CountsReady entry`;
  `CountedDropsNatAbsTablesModuleCallRefines`: `StaticValues.PlacedAt caller`,
  `OnceStatics.Warm caller` (`Closing.TablesWarm`), `CountsReady entry` and
  `countedBigArguments caller arguments`; both `natAbsScope`.
  `CountedDropsNatArithNatAbsTablesModuleCallRefines`: the premises of
  `CountedDropsNatAbsTablesModuleCallRefines`; `natArithNatAbsScope`.
- `ArrayCallRefines`: `arrayPremises` (the caller world ties its array objects to memory, and its
  string objects in a program that defines a `String` extern, at the entry and to the return);
  `arrayScope`. `CountedArrayCallRefines`: `arrayPremises` and `CountsReady caller` (the heap
  of the caller world encodes its counts); `arrayScope`. `ArrayCallRefinesAt`: the same;
  `<runtime>, ` then `arrayTieScope`. The module forms `ArrayModuleCallRefines`,
  `CountedArrayModuleCallRefines` and `ArrayModuleCallRefinesAt`: the same as the claims of one
  body. `ArrayContractCallRefines` (the contract route at the reads of the table): `arrayPremises`
  (as for `ContractCallRefines`, the tie `MpzTied` of its ghost is no premise);
  `contractArrayScope`. `HeaderArrayContractCallRefines` (the same at the inline-closure header):
  `arrayPremises`; `headerContractArrayScope`. `CountedContractArrayModuleCallRefines` (the contract
  module route with checked drops at the reads of the table): `CountsReady entry`,
  `countedBigArguments caller arguments` and `readPremise`; `contractArrayScope`.
  `HeaderCountedContractArrayModuleCallRefines` (the same at the inline-closure header): those
  premises; `headerContractArrayScope`. The claims at statics: `ArrayGroundCallRefines`:
  `arrayPremises` and `GroundStatics.Placed caller`; `ArrayStaticCallRefines`: `arrayPremises` and
  `StaticValues.PlacedAt caller`; both `arrayScope`. `ArrayGroundStringInitialRuns` (from the
  initial memory of the program, whose world places the statics with the values of their strings,
  and the initial source state) and `ArrayGroundValueInitialRuns` (the same with the string or the
  constructor object of each static): no premise, since neither has a premise about the caller
  world (each is a call refinement from that world for the terminating source runs of the body
  from typed arguments, not the startup of the program); `arrayScope` then `, from the initial
  memory and the initial source state`. The restrictions of the
  source steps of the `Array` calls, such as `Array.push` only in place, are not premises: the
  report states them as domains (`arrayDomains`).
- `NatCallRefines`, `NatModuleCallRefines`: none (the MPZ tie at every ghost of the route is in
  the scope); `natCallScope`.
- `Source.Claim.TotalCorrect` (the level-(3) certificate of a header row): none;
  `statement CertiLean.Source.Claim.TotalCorrect`, the transition system of its statement.
- `ToClight.GroundRefines` (a simple ground declaration, `groundVerdict?`) and
  `Closing.GroundClaim` (one whose value has closures: `GroundRefines` at every `globals` and the
  agreement of the globals of every input with the closure functions): none; `groundRefinesScope`.
- the claim of the covered route (`coveredPremises?`): `ImageUnshared entry` (owned arguments share
  no object), and `TaggedBelow32 entry` too for `CoveredCasesEntryRefines` (boxed scalars among the
  arguments and the object fields of their image below `2 ^ 32`), and these and
  `ObjectShape.Holds layoutsOf entry` for `CoveredJoinsEntryRefines` (the arguments at the
  parameters that `layoutsOf` gives layouts are tagged values below `2 ^ 32` or constructor
  objects of them) and `ObjectShape.Holds fieldLayoutsOf entry` when the claim names field
  layouts (`claimsFieldLayouts`), and these and `ScalarHeapReady entry` for
  `CoveredScalarJoinsEntryRefines` (a claim at level (1) under that premise too: the world of the
  boundary relates the scalar fields of the source heap to the placed memory at the entry); for
  `CoveredEntryRefinesWarm`
  and `CoveredEntryRefinesWarmFrom`, the claims of the covered read route, after its typing hypothesis, `ImageUnshared entry` and the
  conjuncts of its caller premise (`StaticValues.PlacedAt caller` and `OnceStatics.Warm caller`
  at `Closing.TablesWarm`); `coveredScope`, and `coveredFromScope` for
  `CoveredEntryRefinesWarmFrom`. For `ReadCallRefines true`, the claim of the owned
  reads of the covered read route, after its typing hypothesis: `Persistent statics entry`,
  `Invariant.Entry entry`, `ChildrenPresent entry`, `CascadeHeap entry`,
  `ArgumentsAllocated entry`, `ParametersTyped entry`, `CountsReady entry` and the conjuncts of its
  caller premise; `readScope`.
- `OwnedBigCallRefinesFromAtPrims room 0` (the claim `f.certified.owned_big` of the linked drops
  route at the owned locals beside the big numbers, from a room for the increments of the body):
  `OwnedLocalsReady entry` (the owned parameters outside the big numbers are owned locals),
  `DropsBig entry` (the big-number parameters that hold heap addresses read big numbers),
  `CountsReady <room> caller` (the counts of the caller world have room for `room` increments) and
  `MpzTied caller`; `<runtime>` of its base runtime, then ` with the assumed big-number contracts`.
  It is a claim at level (1) under these premises. The claim `OwnedBigCallRefinesAtPrims` at the
  room `0` has no entry.
-/
def claimForm? (env : Environment) (type : Expr) : Option ClaimForm :=
  if let some (premises, scope) := coveredPremises? env type then some ⟨premises, scope⟩ else
  let body := type.consumeMData.getForallBody.consumeMData
  let arguments := body.getAppArgs
  let runtimeText (runtime : Expr) : String :=
    if runtime.consumeMData.isBVar then "every runtime interface"
    else if runtime.consumeMData.getAppFn.isConstOf ``CertiLean.EndToEnd.dispatcher then
      "EndToEnd.dispatcher"
    else s!"runtime {runtime.consumeMData.getAppFn.constName?.getD Name.anonymous}"
  let atArg (index : Nat) (premises : Array String) : Option ClaimForm :=
    arguments[index]?.map fun runtime => ⟨premises, runtimeText runtime⟩
  let counts := #["CountsReady entry"]
  let big := "countedBigArguments caller arguments"
  let deep := "DeepParams caller arguments"
  let shaped := #["ParametersShaped entry"]
  let represent : Array String :=
    if arguments[4]?.any (typeContextComplete env) then #[] else #["ParametersRepresent entry"]
  let warm := #["OnceStatics.Warm caller"]
  let contract := "EndToEnd.dispatcher with the assumed big-number contracts"
  let dispatcher := "EndToEnd.dispatcher"
  let initialForm (claim : Expr) (premises : Array String) : Option ClaimForm :=
    let initial := ", from the initial memory and the empty source heap"
    match claim.consumeMData.getAppFn.constName? with
    | some `CertiLean.EndToEnd.EntryCountedInitialRuns => some ⟨premises, dispatcher ++ initial⟩
    | some `CertiLean.EndToEnd.ModuleEntryCountedInitialRunsWith =>
        claim.consumeMData.getAppArgs[1]?.map fun runtime =>
          ⟨premises, runtimeText runtime ++ initial⟩
    | some `CertiLean.EndToEnd.CountedDropsModuleInitialRuns =>
        some ⟨premises, contract ++ initial⟩
    | some `CertiLean.EndToEnd.HeaderCountedDropsModuleInitialRuns =>
        some ⟨premises, "generated-main data runtime with the assumed big-number contracts" ++
          initial⟩
    | some `CertiLean.EndToEnd.CountedDropsNatArithModuleInitialRuns =>
        some ⟨premises, natArithScope ++ initial⟩
    | some `CertiLean.EndToEnd.HeaderCountedDropsNatArithModuleInitialRuns =>
        some ⟨premises, headerNatArithScope ++ initial⟩
    | some `CertiLean.EndToEnd.CountedDropsNatCallModuleInitialRuns =>
        some ⟨premises, natArithCallScope ++ initial⟩
    | _ => none
  match body.getAppFn.constName? with
  | none => none
  | some name =>
  match name with
  | `CertiLean.EndToEnd.Refines => some ⟨#[], "every runtime interface"⟩
  | `CertiLean.EndToEnd.ObjectRefines =>
      some ⟨#[], "IsScalarRuntimeLayer.extend without lean_is_scalar"⟩
  | `CertiLean.EndToEnd.CallRefines | `CertiLean.EndToEnd.ModuleCallRefines =>
      some ⟨#[], dispatcher⟩
  | `CertiLean.EndToEnd.ModuleCallRefinesAt | `CertiLean.Runtime.Header.Inline.Computes =>
      atArg 1 #[]
  | `CertiLean.EndToEnd.EntryCountedRefines | `CertiLean.EndToEnd.ModuleEntryCountedRefines =>
      some ⟨counts, dispatcher⟩
  | `CertiLean.EndToEnd.ModuleEntryCountedRefinesAt
  | `CertiLean.EndToEnd.ModuleEntryCountedRefinesWith => atArg 1 counts
  | `CertiLean.EndToEnd.EntryCountedInitialRuns
  | `CertiLean.EndToEnd.ModuleEntryCountedInitialRunsWith =>
      initialForm body #["empty source heap at the entry"]
  | `CertiLean.EndToEnd.ScalarEntry => arguments[1]?.bind (initialForm · #[])
  | `CertiLean.CompCert.V318.Concrete.Runtime.ShapedCallRefines
  | `CertiLean.CompCert.V318.Concrete.Runtime.ShapedModuleCallRefines => atArg 1 shaped
  | `CertiLean.CompCert.V318.Concrete.Runtime.TypedModuleCallRefines => atArg 1 represent
  | `CertiLean.CompCert.V318.Concrete.Runtime.CountedTypedCallRefines
  | `CertiLean.CompCert.V318.Concrete.Runtime.CountedTypedModuleCallRefines =>
      atArg 1 (represent ++ counts)
  | `CertiLean.CompCert.V318.Concrete.Runtime.FieldTypedCallRefines =>
      atArg 1 (represent ++ #["ParametersClaimed entry"])
  | `CertiLean.CompCert.V318.Concrete.Runtime.ScalarTypedCallRefinesWith =>
      atArg 1 (represent ++ #["ParametersClaimed entry", "ScalarHeapReady caller"] ++
        if arguments[6]?.any (·.consumeMData.isConstOf ``Bool.true) then
          #["CountsReady caller"] else #[])
  | `CertiLean.CompCert.V318.Concrete.Runtime.FieldShapedCallRefines =>
      atArg 1 #["ParametersShaped entry", "ParametersClaimed entry"]
  | `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedCallRefines
  | `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedModuleCallRefines =>
      atArg 1 (shaped ++ counts)
  | `CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedCallRefines =>
      atArg 1 #["ParametersShaped entry", "ParametersClaimed entry", "ScalarHeapReady caller"]
  | `CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedCallRefinesWith =>
      atArg 1 (#["ParametersShaped entry", "ParametersClaimed entry", "ScalarHeapReady caller"] ++
        if arguments[6]?.any (·.consumeMData.isConstOf ``Bool.true) then
          #["CountsReady caller"] else #[])
  | `CertiLean.CompCert.V318.Concrete.Runtime.ArgumentsCountedRefines =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry", "CountsReady entry"],
        s!"{runtimeText runtime} from callers whose arguments are ArgumentsReady and whose memory \
          is CountsReady at the headroom: uncounted objects and single-threaded constructors \
          only, one thread"⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.TaggedArgumentsCountedRefines =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry", "ConstructorsTagged entry",
          "ObjectTagDiscriminant arguments", "CountsReady entry"],
        s!"{runtimeText runtime} from callers whose arguments are ArgumentsReady constructor \
          values in a ConstructorsTagged entry frame and whose memory is CountsReady at the \
          headroom: uncounted objects and single-threaded constructors only, one thread"⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.StaticsCountedRefines =>
      atArg 1 #["StaticValues.PlacedAt caller", "CountedArgumentsReady entry",
        "Persistent statics entry", "CountsReady entry"]
  | `CertiLean.CompCert.V318.Concrete.Runtime.TaggedStaticsCountedRefines =>
      atArg 1 #["StaticValues.PlacedAt caller", "CountedArgumentsReady entry",
        "ConstructorsTagged entry", "ObjectTagDiscriminant arguments", "Persistent statics entry",
        "CountsReady entry"]
  | `CertiLean.EndToEnd.ModuleEntryClosureCountedRefinesWith =>
      atArg 1 #["CountsReady entry", "EmbeddedClosureHeapRelation caller"]
  | `CertiLean.EndToEnd.ModuleEntryClosureOwnedRefines =>
      atArg 1 #["ArgumentsReady entry", "CountsFit entry", "CountsReady entry",
        "EmbeddedClosureHeapRelation caller"]
  | `CertiLean.EndToEnd.GroundCallRefines => some ⟨#["GroundStatics.Placed caller"], dispatcher⟩
  | `CertiLean.EndToEnd.StaticCallRefines => some ⟨#["StaticValues.Placed caller"], dispatcher⟩
  | `CertiLean.EndToEnd.StaticCallRefinesAt =>
      some ⟨#["StaticValues.PlacedAt caller"], dispatcher⟩
  | `CertiLean.EndToEnd.OnceCallRefines => some ⟨warm, dispatcher⟩
  | `CertiLean.EndToEnd.OnceInitialRefines =>
      if type.consumeMData.isForall then none
      else some ⟨#[], "EndToEnd.onceColdDispatcher, from the initial memory of the program"⟩
  | `CertiLean.EndToEnd.WarmCallRefines =>
      arguments[2]?.map fun premise => ⟨warmPremises env 4 premise, dispatcher⟩
  | `CertiLean.EndToEnd.WarmCountedRefines =>
      arguments[2]?.map fun premise => ⟨warmPremises env 4 premise ++ counts, dispatcher⟩
  | `CertiLean.EndToEnd.WarmCountedRefinesAt =>
      match arguments[4]?, arguments[1]? with
      | some premise, some runtime =>
          some ⟨warmPremises env 4 premise ++ counts, runtimeText runtime⟩
      | _, _ => none
  | `CertiLean.EndToEnd.Closing.WarmModuleCallRefinesAt =>
      match arguments[0]?, arguments[2]? with
      | some premise, some runtime => some ⟨warmPremises env 4 premise, runtimeText runtime⟩
      | _, _ => none
  | `CertiLean.EndToEnd.Closing.WarmModuleCountedRefinesAt =>
      match arguments[0]?, arguments[2]? with
      | some premise, some runtime =>
          some ⟨warmPremises env 4 premise ++ counts, runtimeText runtime⟩
      | _, _ => none
  | `CertiLean.EndToEnd.Closing.WarmModuleValueInitialRuns =>
      arguments[1]?.map fun runtime =>
        ⟨#[], s!"{runtimeText runtime}, from the initial memory and the initial source state"⟩
  | `CertiLean.EndToEnd.GroundInitialRefines | `CertiLean.EndToEnd.GroundStringInitialRefines
  | `CertiLean.EndToEnd.GroundStringInitialRuns
  | `CertiLean.EndToEnd.GroundConstructorInitialRefines
  | `CertiLean.EndToEnd.GroundConstructorInitialRuns
  | `CertiLean.EndToEnd.GroundValueConstructorInitialRuns =>
      some ⟨#[], "EndToEnd.dispatcher at the initial memory"⟩
  | `CertiLean.EndToEnd.ContractCallRefines | `CertiLean.EndToEnd.ContractModuleCallRefines =>
      some ⟨#[], contract⟩
  | `CertiLean.EndToEnd.ContractOnceCallRefines
  | `CertiLean.EndToEnd.ContractOnceModuleCallRefines => some ⟨warm, contract⟩
  | `CertiLean.EndToEnd.ContractTablesModuleCallRefines =>
    some ⟨#["StaticValues.PlacedAt caller"] ++ warm, contract⟩
  | `CertiLean.EndToEnd.ContractTablesValueInitialRuns =>
    some ⟨#[], s!"{contract}, from the initial memory and the initial source state"⟩
  | `CertiLean.EndToEnd.CountedContractCallRefines
  | `CertiLean.EndToEnd.CountedContractModuleCallRefines => some ⟨counts, contract⟩
  | `CertiLean.EndToEnd.CountedDropsModuleCallRefines => some ⟨counts.push big, contract⟩
  | `CertiLean.EndToEnd.CountedDropsTablesModuleCallRefines =>
    some ⟨#["StaticValues.PlacedAt caller"] ++ warm ++ counts.push big, contract⟩
  | `CertiLean.EndToEnd.DeepSetsModuleCallRefines =>
      some ⟨counts.push deep, contract⟩
  | `CertiLean.EndToEnd.ContractCallRefinesTied
  | `CertiLean.EndToEnd.ContractModuleCallRefinesTied =>
      arguments[1]?.map fun runtime => ⟨#[],
        if runtime.consumeMData.getAppFn.isConstOf ``CertiLean.EndToEnd.dispatcher then contract
        else s!"statement {name} at {runtimeText runtime}"⟩
  | `CertiLean.EndToEnd.HeaderContractCallRefines
  | `CertiLean.EndToEnd.HeaderContractModuleCallRefines =>
      some ⟨#[], "generated-main data runtime with the assumed big-number contracts"⟩
  | `CertiLean.EndToEnd.HeaderCountedContractModuleCallRefines =>
      some ⟨counts, "generated-main data runtime with the assumed big-number contracts"⟩
  | `CertiLean.EndToEnd.HeaderCountedDropsModuleCallRefines =>
      some ⟨counts.push big, "generated-main data runtime with the assumed big-number contracts"⟩
  | `CertiLean.EndToEnd.HeaderDeepSetsModuleCallRefines =>
      some ⟨counts.push deep,
        "generated-main data runtime with the assumed big-number contracts"⟩
  | `CertiLean.EndToEnd.HeaderContractOnceCallRefines =>
      some ⟨warm, "generated-main data runtime with the assumed big-number contracts"⟩
  | `CertiLean.EndToEnd.CoveredContractCallRefines =>
      some ⟨#["CoveredFact entry", "CountsReady caller", "1 + (headroom + budget) < 2 ^ 31",
          "MpzTied caller"],
        "generated-main data runtime with the assumed big-number contracts"⟩
  | `CertiLean.EndToEnd.HeaderContractShapedCallRefines =>
      some ⟨shaped ++ #["CountsReady caller", "MpzTied caller"],
        "generated-main data runtime with the assumed big-number contracts"⟩
  | `CertiLean.EndToEnd.HeaderContractTypedCallRefines =>
      some ⟨(if arguments[1]?.any (tableComplete env) then #[] else #["ParametersOfTypes entry"]) ++
          #["CountsReady caller", "MpzTied caller"],
        "generated-main data runtime with the assumed big-number contracts"⟩
  | `CertiLean.EndToEnd.NatArithCallRefines => some ⟨#[], natArithScope⟩
  | `CertiLean.EndToEnd.NatArithOnceModuleCallRefines => some ⟨warm, natArithScope⟩
  | `CertiLean.EndToEnd.CountedNatArithCallRefines
  | `CertiLean.EndToEnd.CountedNatArithModuleCallRefines => some ⟨counts, natArithScope⟩
  | `CertiLean.EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines =>
      some ⟨counts.push big, natArithScope⟩
  | `CertiLean.EndToEnd.CountedDropsNatArithTablesModuleCallRefines =>
      some ⟨#["StaticValues.PlacedAt caller"] ++ warm ++ counts.push big, natArithScope⟩
  | `CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines =>
      some ⟨counts.push big, natArithCallScope⟩
  | `CertiLean.EndToEnd.DeepSetsNatArithModuleCallRefines =>
      some ⟨counts.push deep, natArithScope⟩
  | `CertiLean.EndToEnd.HeaderNatArithCallRefines => some ⟨#[], headerNatArithScope⟩
  | `CertiLean.EndToEnd.HeaderNatArithOnceModuleCallRefines => some ⟨warm, headerNatArithScope⟩
  | `CertiLean.EndToEnd.CountedNatArithOnceModuleCallRefines =>
      some ⟨warm ++ counts, natArithScope⟩
  | `CertiLean.EndToEnd.HeaderCountedNatArithOnceModuleCallRefines =>
      some ⟨warm ++ counts, headerNatArithScope⟩
  | `CertiLean.EndToEnd.HeaderCountedNatArithModuleCallRefines =>
      some ⟨counts, headerNatArithScope⟩
  | `CertiLean.EndToEnd.HeaderCountedDropsNatArithModuleCallRefines =>
      some ⟨counts.push big, headerNatArithScope⟩
  | `CertiLean.EndToEnd.HeaderDeepSetsNatArithModuleCallRefines =>
      some ⟨counts.push deep, headerNatArithScope⟩
  | `CertiLean.EndToEnd.IntArithCallRefines | `CertiLean.EndToEnd.IntArithModuleCallRefines =>
      some ⟨#[], intArithScope⟩
  | `CertiLean.EndToEnd.IntArithOnceCallRefines
  | `CertiLean.EndToEnd.IntArithOnceModuleCallRefines => some ⟨warm, intArithScope⟩
  | `CertiLean.EndToEnd.CountedIntArithCallRefines => some ⟨counts, intArithScope⟩
  | `CertiLean.EndToEnd.Closing.Input.CountedDropsIntArithModuleCallRefines =>
      some ⟨counts.push big, intArithScope⟩
  | `CertiLean.EndToEnd.CountedNatAbsCallRefines => some ⟨counts, natAbsScope⟩
  | `CertiLean.EndToEnd.CountedDropsNatAbsTablesModuleCallRefines =>
      some ⟨#["StaticValues.PlacedAt caller"] ++ warm ++ counts.push big, natAbsScope⟩
  | `CertiLean.EndToEnd.CountedDropsNatArithNatAbsTablesModuleCallRefines =>
      some ⟨#["StaticValues.PlacedAt caller"] ++ warm ++ counts.push big, natArithNatAbsScope⟩
  | `CertiLean.EndToEnd.HeaderIntArithCallRefines => some ⟨#[], headerIntArithScope⟩
  | `CertiLean.EndToEnd.HeaderIntArithOnceCallRefines => some ⟨warm, headerIntArithScope⟩
  | `CertiLean.EndToEnd.ArrayCallRefines => some ⟨arrayPremises, arrayScope⟩
  | `CertiLean.EndToEnd.NatCallRefines | `CertiLean.EndToEnd.NatModuleCallRefines =>
      some ⟨#[], natCallScope⟩
  | `CertiLean.EndToEnd.CountedArrayCallRefines =>
      some ⟨arrayPremises.push "CountsReady caller", arrayScope⟩
  | `CertiLean.EndToEnd.ArrayCallRefinesAt =>
      arguments[1]?.map fun runtime => ⟨arrayPremises, s!"{runtimeText runtime}, {arrayTieScope}"⟩
  | `CertiLean.EndToEnd.ArrayModuleCallRefines => some ⟨arrayPremises, arrayScope⟩
  | `CertiLean.EndToEnd.CountedArrayModuleCallRefines =>
      some ⟨arrayPremises.push "CountsReady caller", arrayScope⟩
  | `CertiLean.EndToEnd.ArrayModuleCallRefinesAt =>
      arguments[1]?.map fun runtime => ⟨arrayPremises, s!"{runtimeText runtime}, {arrayTieScope}"⟩
  | `CertiLean.EndToEnd.ArrayContractCallRefines => some ⟨arrayPremises, contractArrayScope⟩
  | `CertiLean.EndToEnd.CountedContractArrayModuleCallRefines =>
      some ⟨counts ++ #[big, readPremise], contractArrayScope⟩
  | `CertiLean.EndToEnd.HeaderCountedContractArrayModuleCallRefines =>
      some ⟨counts ++ #[big, readPremise], headerContractArrayScope⟩
  | `CertiLean.EndToEnd.HeaderArrayContractCallRefines =>
      some ⟨arrayPremises, headerContractArrayScope⟩
  | `CertiLean.EndToEnd.ArrayGroundCallRefines =>
      some ⟨arrayPremises.push "GroundStatics.Placed caller", arrayScope⟩
  | `CertiLean.EndToEnd.ArrayStaticCallRefines =>
      some ⟨arrayPremises.push "StaticValues.PlacedAt caller", arrayScope⟩
  | `CertiLean.EndToEnd.ArrayGroundStringInitialRuns
  | `CertiLean.EndToEnd.ArrayGroundValueInitialRuns =>
      some ⟨#[], s!"{arrayScope}, from the initial memory and the initial source state"⟩
  | `CertiLean.Source.Claim.TotalCorrect =>
      some ⟨#[], "statement CertiLean.Source.Claim.TotalCorrect"⟩
  | `CertiLean.EmitC.ToClight.GroundRefines => some ⟨#[], groundRefinesScope⟩
  | `CertiLean.EndToEnd.Closing.GroundClaim => some ⟨#[], groundRefinesScope⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.OwnedBigCallRefinesFromAtPrims =>
      let room := ((arguments[0]?.bind (·.consumeMData.nat?)).map toString).getD "headroom"
      arguments[3]?.map fun base =>
        let runtime := match base.consumeMData with
          | .lam _ _ result _ =>
              if result.hasLooseBVars then "every runtime interface" else runtimeText result
          | other => runtimeText other
        ⟨#["OwnedLocalsReady entry", "DropsBig entry", s!"CountsReady {room} caller",
            "MpzTied caller"],
          s!"{runtime} with the assumed big-number contracts"⟩
  | _ => none

/-- The premises of the claim of the certified function whose refinement theorem is `refines`, in
`env`, the environment where certify proved it (`claimForm?`): none when there is no such theorem
or certify does not classify its statement. -/
def claimPremises (env : Environment) (refines : Name) : Option (Array String) :=
  (env.find? refines).bind fun info => (claimForm? env info.type).map (·.premises)

/-- The runtime scope of the claim of the certified function whose refinement theorem is `refines`
(`claimForm?`): `no theorem <refines>` when there is none, and
`unclassified statement <head>` when certify does not classify its statement, whose head constant
after the leading binders is `<head>`. -/
def claimScope (env : Environment) (refines : Name) : String :=
  match env.find? refines with
  | none => s!"no theorem {refines}"
  | some info =>
      match claimForm? env info.type with
      | some form => form.scope
      | none => s!"unclassified statement \
          {(info.type.consumeMData.getForallBody.consumeMData.getAppFn.constName?).getD
            Name.anonymous}"

/--
How the C text of a certified function was compared with Lean's emitter.
-/
inductive BridgeComparison where
  /-- The bridge phase compared the recording with `emitCForDecls`, the C file of the module. -/
  | exact
  /-- The bridge phase compared the recording with Lean's emitter on its sections alone, with the
  declarations of the closed terms whose chains the recording leaves out adapted
  (`Recording.isCut`): the C text is that of an adapted file, not of the module's C file. -/
  | adapted
  /-- No comparison: the header route (`headerRoute?`) certifies the lean.h body of the header
  row of an `@[extern]` function, whose C function the module's C file does not define, before
  the record and bridge phases. -/
  | header
  deriving BEq, Repr

/-- The bridge comparison of the function with the verdict `verdict`, none when it is not
certified: `header` when the header route certified it (the fragment `headerFragment`, which no
other route gives), otherwise `adapted` when its recording is cut (`cut`) and `exact` when not.
certify reaches the certified verdict of every route other than the header route only after the
bridge phase. -/
def BridgeComparison.ofVerdict? (verdict : Verdict) (cut : Bool) : Option BridgeComparison :=
  match verdict with
  | .certified certified =>
      some (if certified.fragment == headerFragment then .header
        else if cut then .adapted else .exact)
  | .rejected _ => none

/-- The line of the plain report under a certified function whose recording the bridge phase
compared with Lean's emitter on its sections alone (`BridgeComparison.adapted`, `claimLines`). -/
def adaptedLine : String :=
  "  bridge: adapted (compared with Lean's emitter on its sections alone, with the declarations of \
    the closed terms whose chains the recording leaves out turned into their once cells, slots and \
    initializer prototypes, not with emitCForDecls)"

/-- The line of the plain report under a certified function whose claim certify does not
classify (`claimForm?`, `claimLines`). -/
def unclassifiedLine : String :=
  "  claim: unclassified (certify does not read the premises of this statement; they are those \
    of the theorem, and the report lists none)"

/-- The lines of the plain report under a certified function, after its verdict line, from the
premises `premises` of its claim (`claimPremises`), the domains `domains` of the source steps of
its calls (`Tactic.Header.stepDomains`, `arrayDomains`), its bridge comparison `bridge?`
(`BridgeComparison.ofVerdict?`) and whether certify classifies its claim (`classified`):
`unclassifiedLine` when it does not, `  premise: p` for each premise, then `  domain: d` for each
domain, then `adaptedLine` when adapted. A function of the header route has no line of its
comparison: its verdict line names the fragment `header` and the header row. -/
def claimLines (premises domains : Array String) (bridge? : Option BridgeComparison)
    (classified : Bool) : Array String :=
  (if classified then #[] else #[unclassifiedLine]) ++
    premises.map (s!"  premise: {·}") ++ domains.map (s!"  domain: {·}") ++
    (if bridge? == some .adapted then #[adaptedLine] else #[])

/-- The fields of the JSON report of a function from the same data as `claimLines`:
`"claim": "unclassified"` when certify does not classify its claim, `premises` and `domains` when
they are not empty, and `"bridge": "adapted"` or `"bridge": "header"` at those comparisons: a
certified function without the field was compared with `emitCForDecls` exactly
(`BridgeComparison.exact`). -/
def claimFields (premises domains : Array String) (bridge? : Option BridgeComparison)
    (classified : Bool) : List (String × Json) :=
  (if classified then [] else [("claim", toJson "unclassified")]) ++
    (if premises.isEmpty then [] else [("premises", toJson premises)]) ++
    (if domains.isEmpty then [] else [("domains", toJson domains)]) ++
    (match bridge? with
      | some .adapted => [("bridge", toJson "adapted")]
      | some .header => [("bridge", toJson "header")]
      | _ => [])

/-- The text of the layouts `layouts` of the local `localName` of a claim (`claimLayouts`):
`n: tag t (objects o, size_t u, scalar bytes s), …`, or `n: none` for no layout. -/
def layoutsText (localName : Name)
    (layouts : List ConstructorLayout) : String :=
  s!"{localName}: " ++ if layouts.isEmpty then "none" else ", ".intercalate (layouts.map fun l =>
    s!"tag {l.tag} (objects {l.objectFields}, size_t {l.usizeFields}, \
      scalar bytes {l.scalarBytes})")

/-- The layouts of the claim of the certified function whose refinement theorem is `refines`, in
`env` (`joinsLayouts?`): each local of the claim of the covered route with reset blocks with its
constructor layouts; empty for another claim. -/
def claimLayouts (env : Environment) (refines : Name) :
    Array (Name × List ConstructorLayout) :=
  ((env.find? refines).bind fun info => joinsLayouts? env info.type).getD #[]

/-- The lines of the plain report under a certified function, after those of `claimLines`, from
the layouts `layouts` of its claim (`claimLayouts`): `  layouts: t` for each local (`layoutsText`),
then `  no cell: x` for each local of `noCellLocals`: no argument there is a constructor object that
Lean allocates, but a tagged (nullary) argument may be. -/
def layoutLines (layouts : Array (Name × List ConstructorLayout)) :
    Array String :=
  layouts.map (fun (localName, layouts) => s!"  layouts: {layoutsText localName layouts}") ++
    (noCellLocals layouts).map fun localName => s!"  no cell: {localName} (the heap image holds \
      no constructor cell that Lean allocates there: no heap-allocated constructor argument; \
      tagged (nullary) arguments may remain)"

/-- The fields of the JSON report of a function from the same data as `layoutLines`: `layouts`, the
texts of `layoutsText`, and `noCellLocals`, the locals of `noCellLocals`, each when not empty. A
row with `noCellLocals` is no claim on a heap-allocated constructor argument at those locals;
tagged (nullary) arguments may remain. -/
def layoutFields (layouts : Array (Name × List ConstructorLayout)) :
    List (String × Json) :=
  let cells := noCellLocals layouts
  (if layouts.isEmpty then []
    else [("layouts", toJson (layouts.map fun (localName, layouts) =>
      layoutsText localName layouts))]) ++
    (if cells.isEmpty then [] else [("noCellLocals", toJson (cells.map toString))])

/-- Whether the claim whose refinement theorem is `refines`, in `env`, places the new objects of its
heap image after the objects of a caller state (its runtime scope is `coveredFromScope`): an
argument may then name a caller object, which may have scalar fields. -/
def fromCallerClaim (env : Environment) (refines : Name) : Bool :=
  claimScope env refines == coveredFromScope

/-- Whether the claim whose refinement theorem is `refines`, in `env`, places the arguments of its
calls by a heap image: its runtime scope (`claimScope`) is `coveredScope`, `coveredFromScope` or
`noCellScope`, the scopes of the claims of the covered routes. -/
def imageClaim (env : Environment) (refines : Name) : Bool :=
  let scope := claimScope env refines
  scope.startsWith coveredScope || scope == coveredFromScope

/-- The layouts of the parameters of the function `f` (`ConstructorLayout.ofInfo`): each parameter
of its declaration of the compiler's mono phase (`getMonoDecl?`) whose type has at its head an
inductive type with all its constructors in the compiler's cache (`Shaped.typeConstructors?`), one
of them with a field (`hasField`), by its name, in the order of the parameters; empty when the
mono phase has no declaration of `f`. -/
def parameterLayouts (f : Name) : CoreM (Array (Name × List ConstructorLayout)) := do
  let some mono ← Compiler.LCNF.getMonoDecl? f | return #[]
  let mut found := #[]
  for parameter in mono.params do
    let some typeName := parameter.type.getAppFn.constName? | continue
    let some constructors ← Shaped.typeConstructors? typeName | continue
    let layouts := constructors.map CertiLean.Simulation.Concrete.Heap.ConstructorLayout.ofInfo
    if layouts.any hasField then
      found := found.push (parameter.binderName, layouts)
  return found

/-- The lines of the plain report under a certified function whose claim places its arguments by a
heap image (`imageClaim`), from the layouts `parameters` of its parameters (`parameterLayouts`):
`  parameter layouts: t` for each parameter (`layoutsText`), then for each parameter of
`noCellLocals`: `  no cell at the parameter x` when the image holds every object of the arguments,
and `  no new cell at the parameter x` when `fromCaller` (`fromCallerClaim`), where only the new
objects of the image are constructor objects without a scalar area and an argument may name an
uncounted caller object with scalar fields. -/
def parameterLines (fromCaller : Bool) (parameters : Array (Name × List ConstructorLayout)) :
    Array String :=
  parameters.map (fun (parameter, layouts) =>
      s!"  parameter layouts: {layoutsText parameter layouts}") ++
    (noCellLocals parameters).map fun parameter =>
      if fromCaller then s!"  no new cell at the parameter {parameter} (the heap image places no \
        new constructor cell that Lean allocates there: a heap-allocated constructor argument \
        there is an uncounted object of the caller state; tagged (nullary) arguments may remain)"
      else s!"  no cell at the parameter {parameter} (the heap image holds no constructor cell \
        that Lean allocates there: the claim covers no call with a heap-allocated constructor \
        argument there; tagged (nullary) arguments may remain)"

/-- The fields of the JSON report of a function from the same data as `parameterLines`:
`parameterLayouts`, the texts of `layoutsText`, and the parameters of `noCellLocals`, each when not
empty: in `noCellParameters`, or in `noNewCellParameters` when `fromCaller`. A row with
`noCellParameters` is no claim on a heap-allocated constructor argument at those parameters; a
row with `noNewCellParameters` is one only on an uncounted object of the caller state there; at
both, tagged (nullary) arguments may remain. -/
def parameterFields (fromCaller : Bool) (parameters : Array (Name × List ConstructorLayout)) :
    List (String × Json) :=
  let cells := noCellLocals parameters
  (if parameters.isEmpty then []
    else [("parameterLayouts", toJson (parameters.map fun (parameter, layouts) =>
      layoutsText parameter layouts))]) ++
    (if cells.isEmpty then []
      else [(if fromCaller then "noNewCellParameters" else "noCellParameters",
        toJson (cells.map toString))])

/-- The runtime scope `scope` of the claim of a function (`claimScope`) with the layouts
`parameters` of its parameters (`parameterLayouts`): when `scope` is `coveredScope` or
`coveredFromScope` and the heap image holds no constructor cell that Lean allocates at some of the
parameters (`noCellLocals`), `scope` and, at `coveredScope`, that the claim covers no call with a
constructor object of their types there, at `coveredFromScope`, that such an object there is an
uncounted object of the caller state (the image places no new one); `scope` otherwise
(`noCellScope` already names the claimed locals without one). -/
def parameterScope (scope : String) (parameters : Array (Name × List ConstructorLayout)) :
    String :=
  let cells := noCellLocals parameters
  if cells.isEmpty || scope != coveredScope && scope != coveredFromScope then scope
  else
    let names := ", ".intercalate (cells.toList.map toString)
    if scope == coveredFromScope then
      s!"{scope}; at the parameters {names} the heap image places no new constructor cell that \
        Lean allocates (every layout with a field has a scalar area there): a heap-allocated \
        constructor argument there is an uncounted object of the caller state"
    else
      s!"{scope}; at the parameters {names} the heap image holds no constructor cell that Lean \
        allocates (every layout with a field has a scalar area there): the claim covers no call \
        with a constructor object there"

end CertiLeanCertify

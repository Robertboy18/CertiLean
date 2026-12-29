/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Domain
public import CertiLean.Source.Claim.ArrayCall
public import CertiLean.Tactic.Certify.Answers
public import CertiLean.Tactic.Certify.Certify
public import CertiLean.Tactic.Certify.Report.ClosureRuns
public import CertiLean.Tactic.Certify.Report.Returns
public import CertiLean.Tactic.Certify.Report.TableClaim
public import CertiLean.Tactic.Certify.Report.Takes
public import CertiLean.Tactic.Certify.Report.Trees

/-!
# Reading the premises of a claim

The binders, tables and caller premises that the statement of a claim has, read from its type for the report
of `lake exe certify`.
-/

public meta section

open Lean Elab Meta
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify

namespace CertiLeanCertify

/-- Domain of a separate counted claim over a single C program. Its list names the model-callable
members, which can include both a borrowed signature and its boxed version. The ordinary
claim keeps its premises. -/
structure ClosureWorldDomain where
  claim : Name
  world : Name
  functions : List Name
  adapted : Bool

/-- Scope of the auxiliary theorem obtained from `World.refines_ofModule`. -/
def ClosureWorldDomain.scope : String :=
  "Model-callable members only. Lean can select a boxed version for partial application even \
    when both versions pass. Terminating source runs at any nesting depth, with exactly the \
    missing arguments, total arity at most 16 and SharedClosureKept for shared closures \
    (excludes count -1)."

/-- Conditions of the shared program, independent of the ordinary verdict's premises. -/
def ClosureWorldDomain.premises : Array String := #[
  "CodePointers for the shared program",
  "TablesWarm (statics placed for every member and once cells warm at the shared values)",
  "WithCounts 0 and RouteTie for the shared program",
  "AllocationStateRelation and valid reserved blocks",
  "Typed and bound source arguments with related, cast C arguments"]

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
when it has none), a constant alone as the name that `rename` gives it, and `_` past the depth or for any other term;
parenthesized when `argument` and an application with arguments shown, or a quantifier. -/
partial def premiseTermText (env : Environment) (rename : Name → Name) (names : List Name) (depth : Nat)
    (argument : Bool) (e : Expr) : String :=
  let e := e.consumeMData
  let paren (text : String) := if argument then s!"({text})" else text
  if let some name := e.name? then name.toString else
  match e with
  | .forallE name domain body _ =>
      let inner := premiseTermText env rename (name :: names) depth false body
      let binder := name.eraseMacroScopes
      if !body.hasLooseBVar 0 then
        paren s!"{premiseTermText env rename names depth false domain} → {inner}"
      else match domain.consumeMData, body.consumeMData with
        | _, .forallE _ member rest _ =>
            if member.consumeMData.isAppOfArity ``Membership.mem 5 &&
                member.consumeMData.appArg!.consumeMData == .bvar 0 && !rest.hasLooseBVar 0 then
              paren s!"∀ {binder} ∈ {premiseTermText env rename (name :: names) depth false
                member.consumeMData.appFn!.appArg!}, \
                {premiseTermText env rename (name :: name :: names) depth false rest}"
            else paren s!"∀ {binder}, {inner}"
        | _, _ => paren s!"∀ {binder}, {inner}"
  | _ =>
  match e.getAppFn.consumeMData, e.getAppArgs with
  | .const ``Membership.mem _, #[_, _, _, collection, element] =>
      paren s!"{premiseTermText env rename names depth false element} ∈ \
        {premiseTermText env rename names depth false collection}"
  | .const ``Prod.fst _, #[_, _, pair] => s!"{premiseTermText env rename names depth true pair}.1"
  | .const ``Prod.snd _, #[_, _, pair] => s!"{premiseTermText env rename names depth true pair}.2"
  | .bvar index, args =>
      let head := (names[index]?.map (·.eraseMacroScopes.toString)).getD "_"
      if args.isEmpty then head
      else paren (" ".intercalate
        (head :: (args.map (premiseTermText env rename names depth true)).toList))
  | .const ``Eq _, #[_, lhs, rhs] =>
      paren s!"{premiseTermText env rename names depth false lhs} = \
        {premiseTermText env rename names depth false rhs}"
  | .const head _, args =>
      if args.isEmpty then (rename head).toString
      else if depth == 0 then "_"
      else
        let mask := explicitBinders env head
        let shown := (args.toList.zipIdx.filter fun (_, index) => mask[index]?.getD true).map (·.1)
        let last := match head with
          | .str _ last => last
          | _ => head.toString
        if shown.isEmpty then last
        else
          paren (" ".intercalate (last :: shown.map (premiseTermText env rename names (depth - 1) true)))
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
cells are cold or warm with no premise on the caller world. A constant has the name that `rename`
gives it. -/
def coldClaimPremises (env : Environment) (type : Expr) (caller : Bool := true)
    (rename : Name → Name := id) : Array String := Id.run do
  let mut premises := if caller then #["OnceStatics.ColdOrWarm caller"] else #[]
  let mut names : List Name := []
  let mut type := type.consumeMData
  repeat
    match type with
    | .forallE name domain body _ =>
        if !body.hasLooseBVar 0 then
          premises := premises.push s!"{name}: {premiseTermText env rename names 4 false domain}"
        names := name :: names
        type := body.consumeMData
    | _ => break
  return premises

/-- `expr` without its metadata and, while it is a constant that names a definition of `env`, the
value of that definition, without its metadata. A definition for every relation of answers
(`Answers.quantified`) is unfolded at its argument. -/
partial def unfoldNamed (env : Environment) (expr : Expr) : Expr :=
  match expr.consumeMData with
  | .const name _ =>
      match env.find? name with
      | some (.defnInfo info) => unfoldNamed env info.value
      | _ => expr.consumeMData
  | .app (.const name levels) gives =>
      match env.find? name with
      | some (.defnInfo info) =>
          if Answers.quantified info.type then unfoldNamed env (info.value.beta #[gives])
          else .app (.const name levels) gives
      | _ => .app (.const name levels) gives
  | expr => expr

/-- Whether `list` is `[]`, directly or through the definitions of `env` that it names
(`unfoldNamed`), or `List.map f list'` of such a list (`List.map f [] = []` by definition), such as
the table of once cells `cells.map fun entry => (entry.1, entry.2.2)` of `Closing.TablesWarm`. -/
partial def emptyList (env : Environment) (list : Expr) : Bool :=
  let list := unfoldNamed env list
  list.isAppOfArity ``List.nil 1 || (list.isAppOfArity ``List.map 4 && emptyList env list.appArg!)

/-- Whether `table` is a table with no entries: an application of one of the constants `heads`, each
at its arity, whose second-to-last argument is `[]` (`emptyList`), directly or through the
definitions of `env` that it names (`unfoldNamed`). Used at `StaticValues.mk` (`StaticValues.mk []
value`, which every memory places: `StaticValues.placed_nil`) and at `OnceStatics.mk` and
`OnceTarget.statics` (a table of once cells with no cell, warm in every memory:
`OnceStatics.warm_nil`). -/
def emptyTable (env : Environment) (heads : List (Name × Nat)) (table : Expr) : Bool :=
  let table := unfoldNamed env table
  heads.any (fun (head, arity) => table.isAppOfArity head arity) &&
    emptyList env table.appFn!.appArg!

/-- Whether the selector `selector` of a claim (`keptArguments`) picks no parameter, whatever the declaration is: it is
`fun _ => false`, or it asks for the name of the parameter in the empty list (`emptyList`), directly or through the
definitions of `env` that it names. A term of another form counts as one that picks a parameter. -/
def selectsNothing (env : Environment) (selector : Expr) : Bool :=
  match unfoldNamed env selector with
  | .lam _ _ body _ =>
      let body := body.consumeMData
      body.isConstOf ``Bool.false || (body.isAppOfArity ``List.elem 4 && emptyList env body.appArg!)
  | _ => false

/-- Whether the binder at `index` of the type of the constant `head` of `env` has the type
`typeName`, a constant (`ShapeContext`, `ClaimContext`, `Bool`): the check that the argument that a
report reads at `index` of a claim at `head` is the one it means, so that an argument added before
it to the definition of `head` lists the premise again instead of reading another argument. -/
def binderTypeIs (env : Environment) (head : Name) (index : Nat) (typeName : Name) : Bool :=
  (env.find? head).any fun info => go info.type index
where
  /-- Whether the binder at `index` of the binders of `type` has the type `typeName`. -/
  go : Expr → Nat → Bool
    | .forallE _ domain _ _, 0 => domain.consumeMData.isConstOf typeName
    | .forallE _ _ body _, index + 1 => go body index
    | .mdata _ type, index => go type index
    | _, _ => false

/-- The position of the first binder named `binder` among the binders of the type of the constant
`head` of `env`, if it has one: the argument that a report reads by the name of its binder, so that
an argument added before it to the definition of `head` moves the position with it, and a renamed
binder lists the premise again. -/
def binderIndex? (env : Environment) (head : Name) (binder : Name) : Option Nat :=
  (env.find? head).bind fun info => go info.type 0
where
  /-- The position of the binder named `binder` among the binders of `type`, counted from
  `index`. -/
  go : Expr → Nat → Option Nat
    | .forallE name _ body _, index => if name == binder then some index else go body (index + 1)
    | .mdata _ type, index => go type index
    | _, _ => none

/-- The premise on the caller memory of the claims of the counted route when a body reads scalar
fields (`need.scalars`), at any memory and at the reached memories (`EndToEnd.ScalarsFilled`):
`lean_alloc_ctor` leaves a scalar area of 8 bytes or more undefined, and a reached memory may have
an area that no setter has filled yet. -/
def scalarsPremise : String :=
  "ScalarHeapReady caller (the scalar fields of every constructor object are at its block)"

/-- The caller has initialized the table of cached values that this claim reads. -/
def warmPremise : String := "OnceStatics.Warm caller"

/-- The pointer globals of the static table already hold their values. -/
def placedAtPremise : String := "StaticValues.PlacedAt caller"

/-- The static objects of a ground declaration are at their blocks. -/
def placedPremise : String := "GroundStatics.Placed caller"

/-- The premise of the older closure claims on the arguments of the parameters that their selector `tagged` picks, those
that an object `cases` reads. -/
def discriminantsPremise : String :=
  "ObjectTagDiscriminant entry (each argument that a branch on an object reads is a boxed tag below 2^32 or \
    a constructor object)"

/-- The premise of the older closure claims on the arguments of the parameters that their selector `shared` picks. Their
type has no constructors, as that of a closure, and an arm of the leading `cases` releases them. The caller keeps
another reference to each such object, so the release only lowers its count. At the reached memories no object is one
(`EndToEnd.ClosureEntryReached.sharedValues_noObject`), and the text says so. -/
def sharedPremise : String :=
  "SharedValues entry (each closure or other object without constructors that a branch releases has a saturated \
    count or one above the number of arguments that name it; no object at the reached memories has one)"

/-- The premises on constants that the initialization of the program establishes. A claim from
the initial memory after the initializers have run has none of them. -/
def initializedPremises : List String :=
  [warmPremise, placedAtPremise, placedPremise, "StaticValues.Placed caller"]

/-- The premises that the caller premise `premise` of `EndToEnd.WarmCallRefines` or
`Closing.WarmModuleCallRefinesAt` states (a function of the reserved blocks, the allocation and
the memory of the caller world), one for each conjunct of its body, under its binders (`∀ member ∈
members, ...` as its body): `StaticValues.Placed caller`, `StaticValues.PlacedAt caller` and
`OnceStatics.Warm caller` for the conjuncts with these heads (none for `StaticValues.PlacedAt` at a
table with no entries, `emptyTable`, which every memory places: `StaticValues.placed_nil`, and none
for `OnceStatics.Warm` at a table of once cells with no cell, warm in every memory:
`OnceStatics.warm_nil`), `scalarsPremise` for `ScalarHeapReady`, none for `True`, the premises of
the body of a definition at another head constant (such as `Closing.TablesWarm` and
`EndToEnd.ScalarsFilled`), unfolded at most `fuel` times,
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
          if binderTypeIs env ``CertiLean.CompCert.V318.Concrete.Runtime.StaticValues.PlacedAt 2
                ``CertiLean.CompCert.V318.Concrete.Runtime.StaticValues &&
              conjunct.getAppArgs[2]?.any (emptyTable env
              [(``CertiLean.CompCert.V318.Concrete.Runtime.StaticValues.mk, 2)]) then #[]
          else #[placedAtPremise]
      | some ``CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.Warm =>
          if binderTypeIs env ``CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.Warm 1
                ``CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics &&
              conjunct.getAppArgs[1]?.any (emptyTable env
              [(``CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.mk, 2)]) then #[]
          else #[warmPremise]
      | some ``CertiLean.CompCert.V318.Concrete.Runtime.ScalarHeapReady => #[scalarsPremise]
      | some ``True => #[]
      | some name =>
          match fuel, env.find? name with
          | fuel + 1, some (.defnInfo info) =>
              warmPremises env fuel ((info.value.instantiateLevelParams info.levelParams
                conjunct.getAppFn.constLevels!).beta conjunct.getAppArgs)
          | _, _ => #[s!"{name} caller"]
      | none =>
          match fuel with
          | fuel + 1 =>
              if conjunct.isHeadBetaTarget then warmPremises env fuel conjunct.headBeta
              else #["premise caller"]
          | 0 => #["premise caller"]

/-- The last conjunct of `e`: `e` itself unless it is a conjunction `a ∧ b`, then the last
conjunct of `b`. -/
partial def lastConjunct (e : Expr) : Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then lastConjunct e.appArg! else e

end CertiLeanCertify

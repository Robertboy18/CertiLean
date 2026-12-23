/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Header.Domain
import CertiLean.Source.Claim.ArrayCall
import CertiLeanCertify.ClosureRuns
import CertiLeanCertify.Returns
import CertiLeanCertify.TableClaim
import CertiLeanCertify.Takes
import CertiLeanCertify.Trees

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
* `claimTheorem`: the theorem the report classifies, the claim from every reached memory when
  certify generated one, unless that claim has premises and `refines` has none or the function takes
  arrays, `reportedClaim`: what the report states of it, and
  `claimReachedInitial?`: beside it, its corollary from the initial
  memory of the program at an entry with scalar parameters (the JSON field
  `reachedInitialClaim`), and `claimTrees?`: its corollary from argument trees, whose premises
  `treesForm?` reads (`CertiLeanCertify.Trees`), and `returnsForm?` the premises of the return
  claims of a scalar function (`CertiLeanCertify.Returns`);
* `claimDomains` (`CertiLeanCertify.TableClaim`): the restrictions of the source steps of the calls
  of a runtime table that the claim names, which the report prints as domains, not as premises: the
  source model of the array route has no step of `Array.push` on a shared or full array;
* `defaultArmDomains`: the restriction of a claim whose source model reads only tags below `2 ^ 32`
  in a `cases` (`Primitives.smallTags`), one more domain;
* `BridgeComparison` and `BridgeComparison.ofVerdict?`: how the C text of a certified function was
  compared with Lean's emitter: with `emitCForDecls` exactly, on its sections alone with the
  adapted declarations (`Recording.isCut`), or not at all, on the header route, which certifies
  the lean.h body of a header row before the record and bridge phases;
* `claimLines` and `claimFields`: the lines of the plain report under a certified function and the
  fields of its JSON report that state an unclassified claim, its premises, its domains and its
  bridge comparison when it is not exact;
* `claimLayouts`, with `layoutLines` and `layoutFields`: the layouts of the claimed locals of a
  claim of the covered route with reset blocks, read off the term `layoutsOf` of its statement;
* `imageClaim`, `parameterLayouts`, `parameterLines` and `parameterFields`: the layouts of the
  parameters of a function whose claim places its arguments by a heap image, from the compiler's
  mono phase;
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

/-- `expr` without its metadata and, while it is a constant that names a definition of `env`, the
value of that definition, without its metadata. -/
partial def unfoldNamed (env : Environment) (expr : Expr) : Expr :=
  match expr.consumeMData with
  | .const name _ =>
      match env.find? name with
      | some (.defnInfo info) => unfoldNamed env info.value
      | _ => expr.consumeMData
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
          else #["StaticValues.PlacedAt caller"]
      | some ``CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.Warm =>
          if binderTypeIs env ``CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.Warm 1
                ``CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics &&
              conjunct.getAppArgs[1]?.any (emptyTable env
              [(``CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.mk, 2)]) then #[]
          else #["OnceStatics.Warm caller"]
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

/-- The runtime scope of the claim of the covered route (`coveredPremises?`, `claimForm?`): its
arguments are those that a heap image places (`ImageArguments`), whose objects are constructor
objects with their object fields, `size_t` fields and scalar bytes (`ConstructorImage`). -/
def coveredScope : String :=
  "the inline-closure header from callers whose arguments a heap image places (constructor \
    objects with their object fields, size_t fields and scalar bytes) and whose owned arguments \
    are ImageUnshared: no object shared between them or with the fields of the heap image, one \
    thread"

/-- The runtime scope of `CoveredEntryRefinesWarmFrom` (`coveredPremises?`, `claimForm?`): the
heap image places new constructor objects, with their object fields, `size_t` fields and scalar
bytes, after the objects of a caller state, which are uncounted. -/
def coveredFromScope : String :=
  "the inline-closure header from callers whose arguments a heap image places after the \
    uncounted objects of a caller state (new constructor objects with their object fields, \
    size_t fields and scalar bytes) and whose owned arguments are \
    ImageUnshared: no image object shared between them or with the fields of the heap image, one \
    thread"

/-- The scope after the runtime of the counted claims from the memories reached from the initial
memory of the program (`EndToEnd.CountedReachedRuns`), under the premises `others` at any other
memory (`ReachedMemories.others`), joined by ` and `: the text of `countedReachedScope` with
`others` in place of `CountsReady entry`. -/
def countedReachedScopeUnder (others : Array String) : String :=
  ", from every memory reached from the initial memory by emitted closure placements and \
    constructor objects (ClosureEntryReached; the initial memory of every closing input is one, \
    ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, \
    under " ++ " and ".intercalate others.toList

/-- The scope after the runtime of the counted claim from the memories reached from the initial
memory of the program (`EndToEnd.CountedReachedRuns`, `claimForm?`): the claim holds with no
premise at every memory that the emitted closure placements and constructor objects reach from the
initial memory (`EndToEnd.ClosureEntryReached`), the initial memory of every closing input among
them (`EndToEnd.ClosureEntryReached.of_found` at `Closing.Input.emptyInitialWorld`), and under
`CountsReady entry` at any other memory (`ReachedMemories.counted`). -/
def countedReachedScope : String :=
  countedReachedScopeUnder #["CountsReady entry"]

/-- The scope after the runtime of the counted warm claims from the memories reached from an
initial world with statics (`EndToEnd.WarmCountedStaticReachedAt`,
`Closing.WarmModuleCountedStaticReachedAt`, and `EndToEnd.CountedStaticReachedRuns` of the
modules with checked drops and reads of a table, `claimForm?`): the claim holds
under its caller premise at every memory that the emitted closure placements, constructor objects
and stores into the reserved blocks reach from an initial world with statics, at reserved blocks
that are pointer blocks of the statics or valid blocks of no object of the world
(`EndToEnd.ClosureStaticReached`), the initial memory of every closing input among them at the
empty table of statics (`EndToEnd.ClosureStaticReached.of_found` at
`Closing.Input.emptyInitialWorld`), and under the premises `others` at any other memory
(`ReachedMemories.others`), joined by ` and `. -/
def staticReachedScopeUnder (others : Array String) : String :=
  ", from every memory reached from an initial world with statics by emitted closure placements, \
    constructor objects and stores into the reserved blocks, at reserved blocks that are pointer \
    blocks of the statics or valid blocks of no object of the world (ClosureStaticReached; the \
    initial memory of every closing input is one at the empty table of statics, \
    ClosureStaticReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, \
    under " ++ " and ".intercalate others.toList

/-- The scope after the runtime of the claims of the counted route for a body that reads scalar
fields from the complete memories (`EndToEnd.AtComplete`, `claimForm?`): `staticReachedScopeUnder`
with the steps of `EndToEnd.CompleteFrom`, which place a constructor object together with all its
scalar fields, so that no memory between an allocation and the setters after it is among them. The
premises `others` are those at any other memory, joined by ` and `. -/
def completeReachedScopeUnder (others : Array String) : String :=
  ", from every memory reached from an initial world with statics by emitted closure placements, \
    stores into the reserved blocks and constructor objects, each with all its scalar and size_t \
    fields set by the setters of lean.h right after its allocation, to any values (CompleteFrom; \
    at reserved blocks that are pointer blocks of the statics or valid blocks of no object of the \
    world; the initial memory of every closing input is one, CompleteFrom.of_found at \
    Closing.Input.emptyInitialWorld); from any other memory, under " ++
      " and ".intercalate others.toList

/-- `staticReachedScopeUnder` with `CountsReady entry` alone at any other memory
(`ReachedMemories.static`). -/
def staticReachedScope : String :=
  staticReachedScopeUnder #["CountsReady entry"]

/-- The scope after the runtime of the counted claims of the modules with checked drops and reads
of a table at a reached memory with the once cells stored (`EndToEnd.CountedClosedCellRuns`,
`claimForm?`): the run holds from a memory that the stores of the cells reach from an initial
world with statics, where the statics are placed and the cells warm at the values that their
initializers return. -/
def cellsReachedScope : String :=
  ", from a memory reached from an initial world with statics by the stores of the once cells, \
    where the tables are warm with each once cell holding the value its initializer returns"

/-- The memories of the claims of the counted route from its filled once cells: every memory reached
from the one that the initializers fill. With `scalars`, when the function or an initializer reads a
scalar field, by steps that place a constructor object together with all its scalar fields
(`EndToEnd.CompleteFrom`), so that no memory between an allocation and the setters after it is among
them. -/
def afterCellsScope (scalars : Bool) : String :=
  ", from every memory reached from the one that the initializers of the once cells fill" ++
    if scalars then
      " by emitted closure placements, stores into the reserved blocks and constructor objects, each \
        with all its scalar and size_t fields set by the setters of lean.h right after its \
        allocation, to any values (CompleteFrom)"
    else ""

/-- The scope after the runtime of the claim of the counted route from its filled once cells
(`EndToEnd.FilledCellRuns`, `claimForm?`). The source runs of the initializers are its
hypothesis, so it states nothing when one of them does not terminate; the run holds from every memory
reached from the one that the initializers fill (`afterCellsScope`); and the claim does not state that
a call of `lean_obj_once` reaches that memory. -/
def filledCellsScope (scalars : Bool := false) : String :=
  afterCellsScope scalars ++ ", for all \
    terminating source runs of the initializers, one after another from the initial memory of the \
    program: they run in C and each once cell holds the value that its initializer returns (nothing \
    is claimed when one of them does not terminate, and nothing states that a call of lean_obj_once \
    reaches that memory)"

/-- The scope after the runtime of the claim of the counted route from the static objects of the
program (`EndToEnd.StaticModuleRunsAt`, `claimForm?`): the memories of `EndToEnd.StaticPlan.Built`,
the initial memory of the program and those reached from it by the steps of `EndToEnd.CompleteFrom`,
and no other one. As the reached memories of the other claims (`completeReachedScopeUnder`), they
hold constructor objects and closures of a caller (`ClaimForm.covers`). -/
def staticObjectsScope : String :=
  ", from the initial memory of the program, which holds the static objects that the closed terms \
    of the module read, and from every memory reached from it by emitted closure placements and \
    constructor objects, each with all its scalar and size_t fields set by the setters of lean.h \
    right after its allocation, to any values (StaticPlan.Built); nothing is claimed from another \
    memory"

/-- The scope after the runtime of the claim of the counted route from its filled once cells with the
initializers evaluated (`EndToEnd.EvaluatedCellRuns`, `claimForm?`): that of `filledCellsScope`
at one source run of the initializers that the claim gives, so without a hypothesis on them. -/
def evaluatedCellsScope (scalars : Bool := false) : String :=
  afterCellsScope scalars ++ ": they run in \
    the source one after another from the initial memory of the program, by one evaluation of the body \
    of each, they run in C and each once cell holds the value that its initializer returns (nothing \
    states that a call of lean_obj_once reaches that memory)"

/-- What the report states of a claim from the memories reached from an initial memory
(`ClaimForm.reached?`): `predicate`, the predicate of the reached memories, and `others`, every
premise of the claim at any other memory. `claimForm?` builds it with the runtime scope of the
claim, whose text ends with the same premises, and the plain report prints it as the lines
`  reached: ...` and `  other memories: ...` (`reachedLines`), the JSON report as the fields
`reachedScope` and `otherMemoryPremises` (`reachedFields`), both from these fields. -/
structure ReachedMemories where
  /-- The predicate of the reached memories, as the report names it. -/
  predicate : String
  /-- The premises of the claim at any other memory, as the report names them. -/
  others : Array String
  deriving BEq, Repr, Inhabited

/-- The memories of the counted claims from the memories reached from the initial memory
(`countedReachedScopeUnder`): `ClosureEntryReached`, with `CountsReady entry` and the premises
`more` at any other memory (`readPremise` for the claims of the modules with reads of the `Array`
table, `EndToEnd.CountedReachedRuns.of_array`, which derives the read tie at the reached memories
only). -/
def ReachedMemories.counted (more : Array String := #[]) : ReachedMemories :=
  ⟨"ClosureEntryReached", #["CountsReady entry"] ++ more⟩

/-- The memories of the counted warm claims from the memories reached from an initial world with
statics (`staticReachedScopeUnder`): `ClosureStaticReached`, with `CountsReady entry` and the
premises `more` at any other memory (`routeTiePremise` for the claims of the counted route). -/
def ReachedMemories.static (more : Array String := #[]) : ReachedMemories :=
  ⟨"ClosureStaticReached", #["CountsReady entry"] ++ more⟩

/-- The memories of the claims of the counted route for a body that reads scalar fields
(`completeReachedScopeUnder`): `CompleteFrom`, with `CountsReady entry` and the premises `more` at
any other memory. -/
def ReachedMemories.complete (more : Array String := #[]) : ReachedMemories :=
  ⟨"CompleteFrom", #["CountsReady entry"] ++ more⟩

/-- The memories of the closure claims whose kept arguments are laid out by emitted constructor
and closure allocations from the initial memory (`closureRootsScope`,
`closureContractsLayoutScope`): `InitialLayout`, with `ArgumentsReady entry`, `CountsFit entry`,
`CountsReady entry`, `EmbeddedClosureHeapRelation caller` and the premises `more` at any other
memory (`MpzTied caller` for the claim with contract calls). -/
def ReachedMemories.layout (more : Array String := #[]) : ReachedMemories :=
  ⟨"InitialLayout", #["ArgumentsReady entry", "CountsFit entry", "CountsReady entry",
    "EmbeddedClosureHeapRelation caller"] ++ more⟩

/-- The memories of the closure claims whose second part runs from every reached memory
(`closureReachedScope`, `closureReachedFitScope`, `closureUnkeptScope`,
`closureContractsReachedScope`): `ClosureEntryReached`, with `CountsReady entry`,
`EmbeddedClosureHeapRelation caller` and the premises `more` at any other memory. -/
def ReachedMemories.closure (more : Array String := #[]) : ReachedMemories :=
  ⟨"ClosureEntryReached", more ++ #["CountsReady entry", "EmbeddedClosureHeapRelation caller"]⟩

/-- `scope` without the end of the runtime scope of the claims from the reached memories
(`countedReachedScope`, `staticReachedScope`) and what follows it: the runtime scope of the claim
at any memory, which the report compares with the scopes of the contract families. -/
def withoutReached (scope : String) : String :=
  match scope.splitOn countedReachedScope with
  | first :: _ :: _ => first
  | _ => match scope.splitOn staticReachedScope with
    | first :: _ :: _ => first
    | _ => scope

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

/-- Whether `head` is the claim `CoveredJoinsEntryRefines`, `CoveredJoinsPresentEntryRefines` (at
the arguments of the parameters that are not void), `CoveredScalarJoinsEntryRefines` or
`CoveredScalarJoinsPresentEntryRefines` of the covered route with reset blocks, at all ten
arguments. -/
def isJoinsClaim (head : Expr) : Bool :=
  head.isAppOfArity `CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsEntryRefines 10 ||
    head.isAppOfArity `CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsPresentEntryRefines
      10 ||
    head.isAppOfArity `CertiLean.CompCert.V318.Concrete.Runtime.CoveredScalarJoinsEntryRefines
      10 ||
    head.isAppOfArity
      `CertiLean.CompCert.V318.Concrete.Runtime.CoveredScalarJoinsPresentEntryRefines 10

/-- The layouts that the claim of the covered route with reset blocks whose statement is `type`
states: at the head `CoveredJoinsEntryRefines` or `CoveredScalarJoinsEntryRefines` after the
leading binders (`isJoinsClaim`), those of its argument `layoutsOf` (the ninth of ten, before the
field layouts `fieldLayoutsOf`, `claimedLayouts?`); none for another statement. -/
def joinsLayouts? (env : Environment) (type : Expr) :
    Option (Array (Name × List ConstructorLayout)) :=
  let head := type.consumeMData.getForallBody.consumeMData
  if isJoinsClaim head then claimedLayouts? env (head.getArg! 8) else none

/-- Whether the claim of the covered route with reset blocks whose statement is `type` claims field
layouts: at the head `CoveredJoinsEntryRefines` or `CoveredScalarJoinsEntryRefines` after the
leading binders (`isJoinsClaim`), its last argument `fieldLayoutsOf` is not the function
`fun _ => none` that claims none. -/
def claimsFieldLayouts (type : Expr) : Bool :=
  let head := type.consumeMData.getForallBody.consumeMData
  isJoinsClaim head &&
    match head.appArg!.consumeMData with
    | .lam _ _ body _ => !body.consumeMData.isAppOfArity ``Option.none 1
    | _ => true

/-- Whether the context `context` of a claim, a shape context or a claim context, is the empty
one: `fun _ => empty` for the constant `empty` (`Option.none`, `List.nil`), directly or through the
definitions of `env` that it names (`unfoldNamed`). Every argument list meets the premise of the
claim at such a context (`ParametersShaped.unclaimed`, `ParametersClaimed.empty`). -/
def emptyContext (env : Environment) (empty : Name) (context : Expr) : Bool :=
  match unfoldNamed env context with
  | .lam _ _ body _ => body.consumeMData.isAppOfArity empty 1
  | _ => false

/-- Whether the layout `layout` has a field: an object field, a `size_t` field or a scalar byte. -/
def hasField (layout : ConstructorLayout) : Bool :=
  layout.objectFields != 0 || layout.usizeFields != 0 || layout.scalarBytes != 0

/-- The premises and the runtime scope of the claim of the covered route whose statement is
`type` (`Tactic.Certify.CoveredRoute`, `Tactic.Certify.CoveredReadRoute`), none for another
statement. First, under the leading binders of `type`, each hypothesis that no later part of it
depends on, as its statement in short (`premiseTermText`, to depth 1), after its binder name when
the statement names it; then, at the head after the binders: `ImageUnshared entry` and
`TaggedBelow32 entry` at `CoveredCasesEntryRefines`, the claim of a body that begins with object
`cases`; these and `ObjectShape.Holds layoutsOf entry` (the argument at each parameter that
`layoutsOf` gives layouts is a tagged value below `2 ^ 32` or a constructor object of one of them)
at `CoveredJoinsEntryRefines` and `CoveredJoinsPresentEntryRefines` (at the arguments of the
parameters that are not void), the claims of a body whose object `cases` arms may declare reset
blocks, with `ObjectShape.Holds fieldLayoutsOf entry` (the argument at each parameter that
`fieldLayoutsOf` gives field positions is an object whose fields there are constructor objects of
those layouts) when it claims field layouts (`claimsFieldLayouts`), and at
`CoveredScalarJoinsEntryRefines` and `CoveredScalarJoinsPresentEntryRefines` (at the arguments of
the parameters that are not void), the claims of such a body with scalar field reads before its join
points, whose conclusion relates the scalar fields of the source heap to the placed memory at the
entry (`ScalarHeapReady`), all at `coveredScope`;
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
(`warmPremises`); when it ends in `ReadCallReached persistent above` (the claim of the read routes
from the memories reached from an initial world with statics, `f.certified.refines_reached`), the
same but `CountsReady entry`, at `readScope` then `staticReachedScope`. For the claim of the
covered read route the first premise is `∀ entry ∈ cells
_, GeneratedValueType (value entry.1) entry.2.1`: the value map `value` of the statics, the
variable of the claim, gives each once cell of the call table a value of its IR type. -/
def coveredPremises? (env : Environment) (type : Expr) :
    Option (Array String × String × Option ReachedMemories) :=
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
    return some (premises ++ #["ImageUnshared entry", "TaggedBelow32 entry"], coveredScope, none)
  let scalarJoins := type.getAppFn.isConstOf
      `CertiLean.CompCert.V318.Concrete.Runtime.CoveredScalarJoinsEntryRefines ||
    type.getAppFn.isConstOf
      `CertiLean.CompCert.V318.Concrete.Runtime.CoveredScalarJoinsPresentEntryRefines
  if scalarJoins || type.getAppFn.isConstOf
      `CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsEntryRefines ||
      type.getAppFn.isConstOf
        `CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsPresentEntryRefines then
    let fields := if claimsFieldLayouts type then #["ObjectShape.Holds fieldLayoutsOf entry"]
      else #[]
    return some (premises ++ #["ImageUnshared entry", "TaggedBelow32 entry",
      "ObjectShape.Holds layoutsOf entry"] ++ fields, coveredScope, none)
  if !type.isAppOfArity ``Exists 2 then return none
  let .lam _ _ body _ := type.appArg!.consumeMData | return none
  let last := (lastConjunct body).consumeMData
  let shown (head : Name) : List Expr :=
    let mask := explicitBinders env head
    (last.getAppArgs.toList.zipIdx.filter fun (_, index) => mask[index]?.getD true).map (·.1)
  let warm := `CertiLean.CompCert.V318.Concrete.Runtime.CoveredEntryRefinesWarm
  let read := `CertiLean.CompCert.V318.Concrete.Runtime.ReadCallRefines
  if last.getAppFn.isConstOf `CertiLean.CompCert.V318.Concrete.Runtime.CoveredEntryRefines then
    return some (premises.push "ImageUnshared entry", coveredScope, none)
  let warmFrom := `CertiLean.CompCert.V318.Concrete.Runtime.CoveredEntryRefinesWarmFrom
  if last.getAppFn.isConstOf warmFrom then
    let some above := (shown warmFrom)[0]? | return none
    return some (premises.push "ImageUnshared entry" ++ warmPremises env 4 above,
      coveredFromScope, none)
  if last.getAppFn.isConstOf warm then
    let some above := (shown warm)[0]? | return none
    return some (premises.push "ImageUnshared entry" ++ warmPremises env 4 above, coveredScope,
        none)
  let readReached := `CertiLean.CompCert.V318.Concrete.Runtime.ReadCallReached
  let reached := last.getAppFn.isConstOf readReached
  if !(last.getAppFn.isConstOf read || reached) then return none
  let head := if reached then readReached else read
  let some persistent := (shown head)[0]? | return none
  let some above := (shown head)[1]? | return none
  let persistent := persistent.consumeMData
  if !(persistent.isConstOf ``Bool.true || persistent.isConstOf ``Bool.false) then return none
  let statics := if persistent.isConstOf ``Bool.true then #["Persistent statics entry"] else #[]
  let counts := if reached then #[] else #["CountsReady entry"]
  return some (premises ++ statics ++ #["Invariant.Entry entry", "ChildrenPresent entry",
      "CascadeHeap entry", "ArgumentsAllocated entry", "ParametersTyped entry"] ++ counts ++
      warmPremises env 4 above, if reached then readScope ++ staticReachedScope else readScope,
    if reached then some .static else none)

/-- The cold claim of the certified function whose refinement theorem is `refines`, with the last
component of the name of its head and the premises of its statement (`coldClaimPremises`): the
theorem `refines_cold` next to it when its statement is `CertiLean.EndToEnd.OnceColdCallRefines`
(the once route, at the chain of scalar once reads of distinct closed terms at the head of the body
when no once read follows it, `Tactic.Certify.Once.refinesColdClaim`) or
`CertiLean.EndToEnd.OnceCellsCallRefines` (at an object once read at the head of the body when
no once read follows it, `Tactic.Certify.Once.refinesObjectColdClaim`), and none otherwise. -/
def claimCold? (env : Environment) (refines : Name) : Option (Name × String × Array String) :=
  let cold := refines.getPrefix ++ `refines_cold
  match env.find? cold with
  | some info =>
      match info.type.consumeMData.getForallBody.consumeMData.getAppFn.constName? with
      | some head@`CertiLean.EndToEnd.OnceColdCallRefines
      | some head@`CertiLean.EndToEnd.OnceCellsCallRefines =>
          some (cold, head.getString!, coldClaimPremises env info.type)
      | _ => none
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

/-- The runtime scope of `EndToEnd.ByteArrayCallRefines` (`claimScope`). -/
def byteArrayCallScope : String :=
  "EndToEnd.byteArrayCallRuntime with the assumed big-number contracts and the contracts of \
    lean_byte_array_size, lean_byte_array_fget, lean_byte_array_uget, lean_string_validate_utf8, \
    lean_sarray_dec_eq and lean_byte_array_dec_lt, under the MPZ tie at \
    every ghost of the route and the byte array tie"

/-- The runtime scope of `EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines`
(`claimScope`). -/
def natArithCallScope : String :=
  "EndToEnd.dispatcher with the assumed big-number contracts, the Nat arithmetic contracts and \
    the contracts of the exported Nat runtime functions"

/-- The runtime scope of `EndToEnd.HeaderNatArithCallRefines` (`claimScope`). -/
def headerNatArithScope : String :=
  "generated-main data runtime with the assumed big-number contracts and the Nat arithmetic \
    contracts"

/-- The premises of a claim of the array route on the caller world, with the thunk tie under the
premise `thunks` (`claimPremises`): the array tie, the string tie only in a program that defines
the C function of an operation on strings or thunks (`ArrayCall.StringsDefined`) and the thunk tie
only where `thunks` holds of the program. -/
def arrayPremisesAt (thunks : String) : Array String :=
  #["ArrayCall.ArrayTie caller", "StringCall.StringTie caller if ArrayCall.StringsDefined program",
    s!"ThunkCall.ThunkTie caller if {thunks} program"]

/-- The premises of the contract and static claims of the array route on the caller world
(`claimPremises`): the array tie, and the string and thunk ties only in a program that defines the
C function of an operation on strings or thunks (`ArrayCall.StringsDefined`; the tie of the array
route `ArrayCall.RouteTie`). -/
def arrayPremises : Array String :=
  arrayPremisesAt "ArrayCall.StringsDefined"

/-- The premises of `EndToEnd.ArrayCallRefines`, `EndToEnd.CountedArrayCallRefines` and their
module forms on the caller world (`claimPremises`): the array tie, the string tie only in a
program that defines the C function of an operation on strings or thunks and the thunk tie only in
a program that defines `lean_thunk_get_own` (`ArrayCall.ThunksDefined`; the tie
`ArrayCall.GatedRouteTie`). -/
def gatedArrayPremises : Array String :=
  arrayPremisesAt "ArrayCall.ThunksDefined"

/-- The scope of the caller world and of the source runs of `EndToEnd.ArrayCallRefines` after its
runtime (`arrayScope`): from callers under the array tie, and the string and thunk ties in a
program with a `String` or `Thunk` extern (`arrayPremises`), over source runs whose pushes write in
place (the domain of `Array.push`, `arrayDomains`). -/
def arrayTieScope : String :=
  "under the array tie, and the string and thunk ties where a String or Thunk extern is defined, \
    at in-place pushes only"

/-- `arrayTieScope` for the claims of `gatedArrayPremises`: the thunk tie only where `Thunk.get`
is defined. -/
def gatedTieScope : String :=
  "under the array tie, the string tie where a String or Thunk extern is defined and the thunk \
    tie where Thunk.get is defined, at in-place pushes only"

/-- The premise of `EndToEnd.CountedContractArrayModuleCallRefines` on the caller world beside its
counts (`claimPremises`): the read tie, the tie of the array route at the uncounted count, with the
string and thunk ties only in a program that defines the C function of an operation on strings or
thunks. -/
def readPremise : String :=
  "ArrayCall.ReadTie caller (with the string and thunk ties if ArrayCall.StringsDefined program)"

/-- `readPremise` for the claims of the counted route (`routePremises`), whose program may also define a
function of a runtime table that reads strings (`Concrete.Runtime.RouteStrings`). -/
def routeReadPremise : String :=
  "ArrayCall.ReadTie caller (with the string and thunk ties if RouteStrings program)"

/-- The premise of `EndToEnd.ReleasedModuleCallRefines` on the caller world beside its counts
(`claimPremises`): every object of the source heap is uncounted, stuck, or a constructor object,
closure, big number, string, scalar array, object array, thunk or reference with a count of one
thread, with the headers of the strings and scalar arrays, the closures, and the children of the
arrays, thunks and references at their blocks, and with every string, scalar array and object array
in a block of the size computed from its capacity. No multi-threaded count and no counted task,
promise or external object meets it. -/
def releasedPremise : String :=
  s!"ReleasedTie caller ({DropsInitialClaim.releasedTieText}: no multi-threaded count and no \
    counted task, promise or external object)"

/-- What the reached claims with releases of owned objects say of their heaps (`claimScope`): a
memory of `ClosureEntryReached` holds constructor objects and closures only
(`ClosureEntryReached.payload_fits`). -/
def releasedReachedScope : String :=
  ", at heaps of single-threaded constructor objects and closures only: no array, string or big \
    number object and no multi-threaded count"

/-- The premise `PayloadHeaders` at the strings and scalar arrays on the caller world of the claims
whose bodies may release one (`claimPremises`). -/
def headersPremise : String :=
  s!"PayloadHeaders caller ({DropsInitialClaim.scalarHeadersText})"

/-- The premises on the caller world of the claims with releases of owned objects of any kind beside
the counts, at the flag `arrays` of the calls of the `Array` table: `releasedPremise`, and
`readPremise` unless the flag is `false`. -/
def releasedPremises (arrays : Expr) : Array String :=
  if arrays.consumeMData.isConstOf ``Bool.false then #[releasedPremise]
  else #[releasedPremise, readPremise]

/-- The premise at any other memory of the claims of the counted route from the reached memories
(`EndToEnd.CountedReachedRuns.of_route`, `EndToEnd.CountedStaticReachedRuns.of_route`), whose
statement does not name the switches of the tie: the whole tie. `claimReportWithReached` puts the
premises of the claim at any memory in its place, which name the parts of the tie that the switches
ask for (`routePremises`). -/
def routeTiePremise : String :=
  "RouteTie caller (every part of the tie of the counted route)"

/-- The premises on the caller world of the claims of the counted route beside its counts
(`EndToEnd.HeaderRouteModuleCallRefines`, `EndToEnd.HeaderRouteTablesModuleCallRefines`), at the
switches `need` of its tie: the parts of `RouteTie need`, `MpzTied caller` always and each other one
when a switch that asks for it is not `false`; `routeTiePremise` when `need` is no term
`RouteNeeds.mk`. -/
def routePremises (need : Expr) : Array String :=
  let need := need.consumeMData
  if !need.isAppOfArity `CertiLean.CompCert.V318.Concrete.Runtime.RouteNeeds.mk 7 then
    #[routeTiePremise]
  else
    let on (index : Nat) := !(need.getArg! index).consumeMData.isConstOf ``Bool.false
    let part (asked : Bool) (premises : Array String) := if asked then premises else #[]
    #["MpzTied caller (every big number has its value and its header at its block)"] ++
      part (on 0) #[s!"ReleasedObjects caller ({DropsInitialClaim.releasedKindsText})",
        headersPremise] ++
      part (on 0 || on 1) #["EmbeddedClosureHeapRelation caller (every closure is at its block, at the \
        code map of the claim)"] ++
      part (on 2) #["OtherHeaders caller (every object that is no constructor object has its tag at \
        its block)"] ++
      part (on 3) #[scalarsPremise] ++
      part (on 4) #[routeReadPremise] ++
      part (on 5) #["PayloadTie ByteArrayHeld caller (every byte array is at its block)"] ++
      part (on 6) #["ArraysWritable caller (every array that has a count is writable at its block)"]

/-- The runtime scope of the claims of the counted route (`claimScope`): the contracts of
`contractArrayScope` and those of the `Int` arithmetic over the data runtime at the identifiers of
the generated main (`EndToEnd.routeBase`). At `externs = false` its source model has no calls of the
tables of standard externs; at `externs = true` it has them, and the runtime also has the contracts
of `Concrete.Runtime.externBase`. -/
def routeScope (externs : Bool := false) : String :=
  "generated-main data runtime with the assumed big-number, Nat arithmetic, Int arithmetic, Array, \
    String and Thunk contracts" ++
    if externs then " and those of the exported Nat runtime functions, of the exact quotients of \
      Nat and Int, of the slow path of Int.natAbs, of the writes of arrays with any number of \
      references, of the reads of byte arrays, of the number table (conversions between numbers and \
      words, trailing-zero counts, hashes), of the exported functions on floats, of the comparison \
      of names, of the hash of strings and of panicCore" else ""

/-- Whether the switch `switch` of a claim of the counted route, `externs` or `smallTags`, is on:
every term but `false`. -/
def switchOn (switch : Expr) : Bool :=
  !switch.consumeMData.isConstOf ``Bool.false

/-- The domain of a claim at `smallTags = true` (`defaultArmDomains`), which the report prints under
the function. Its first words, `cases default arm`, are the fixed name by which a script counts
these functions. -/
def defaultArmDomain : String :=
  "cases default arm: tag < 2 ^ 32 (Primitives.smallTags): a `cases` with a default arm is taken \
    only on tags below 2^32; no inductive type has more constructors"

/-- Whether a claim of the type `type` reads only tags below `2 ^ 32` in a `cases`: it names a
constant with the switch `smallTags` (`binderIndex?`), the claims of the counted route, and has it
on. -/
def boundsTags (env : Environment) (type : Expr) : Bool :=
  (type.find? fun e =>
    (e.getAppFn.constName?.bind (binderIndex? env · `smallTags)).any fun index =>
      e.getAppArgs[index]?.any switchOn).isSome

/-- The restriction on the default arms of the claims `claims` of a certified function:
`defaultArmDomain` when one of them bounds the tags (`boundsTags`), none otherwise. The source model
of such a claim has no step of a `cases` that reads a tag of `2 ^ 32` or more, so the claim says
nothing about a run that comes to one. -/
def defaultArmDomains (env : Environment) (claims : List Name) : Array String :=
  if claims.any fun claim => (env.find? claim).any fun info => boundsTags env info.type then
    #[defaultArmDomain]
  else #[]

/-- Whether the runtime `runtime` of a claim of the counted route has the contracts of the tables of
standard externs: it names `Concrete.Runtime.externBase` at a switch that is on. -/
def hasExternBase (runtime : Expr) : Bool :=
  (runtime.find? fun e =>
    e.getAppFn.isConstOf ``CertiLean.CompCert.V318.Concrete.Runtime.externBase &&
      e.getAppArgs[0]?.any switchOn).isSome

/-- The premise of a claim for a module that applies closures, on the calls of the closures of other
functions than those that the module certifies and partially applies itself
(`Closing.ArgumentClosuresRun`). The claims of the counted route have `nestedClosuresPremise`. -/
def foreignClosuresPremise : String :=
  s!"ArgumentClosuresRun call (every call of a closure, except of a function that the module \
    certifies and partially applies itself, is a run of a function of the same C file, returns an \
    object and keeps the locals of the caller and the premises on its memory; the run is \
    {closureRunLimit})"

/-- `foreignClosuresPremise` for the claims of the counted route, which state it at each nesting depth
with the calls of that depth (`EndToEnd.RouteForeignClosuresAt`): a call at depth `n + 1` may apply
closures whose calls are at depth `n`. For the closures of functions of the same C file with such a
claim it is a theorem (`EndToEnd.World.closuresRun`). The premise has the same name for every
route. -/
def nestedClosuresPremise : String :=
  "ArgumentClosuresRun calls (at each nesting depth of closure calls, every call of a closure, \
    except of a function that the module certifies and partially applies itself, is a run of a \
    function of the same C file, returns an object and keeps the locals of the caller and the \
    premises on its memory; proved for the closures of functions certified in the same C file, \
    EndToEnd.World.closuresRun)"

/-- The premise of a claim on the calls of the functions that the module partially applies itself
and whose runs the claim does not derive from a certificate (`Closing.BuiltClosuresRun`). -/
def builtClosuresPremise : String :=
  s!"BuiltClosuresRun call (every call of a closure of a function that the module partially applies \
    itself and does not certify is a run of that function, returns an object and keeps the locals \
    of the caller and the premises on its memory; the run is {closureRunLimit})"

/-- The runtime scope of the claims of the counted route for a module that applies closures
(`EndToEnd.HeaderRouteClosuresModuleCallRefines`): `routeScope` with the rules of `lean_apply_n`. An
application of the source model passes exactly the arguments that the closure misses, to a closure of
total arity at most 16, and requires `SharedClosureKept` of a shared one (`MatchedApplyClosure`), so
the claim is silent on every other run. -/
def routeClosuresScope (externs : Bool := false) : String :=
  s!"{routeScope externs} and with lean_apply_n, at every nesting depth of closure calls; silent \
    on a run that applies a closure to fewer or to more arguments than it still needs, one of more \
    than 16 arguments in all, one shared between threads with a single reference left, or one whose \
    function is in another C file"

/-- The runtime scope of `EndToEnd.ArrayCallRefines` (`claimScope`): the runtime with the
contracts of the `Array`, `String` and `Thunk` calls, then `arrayTieScope`. -/
def arrayScope : String :=
  s!"EndToEnd.dispatcher with the assumed Array, String and Thunk contracts, {arrayTieScope}"

/-- `arrayScope` for the claims of `gatedArrayPremises`, with `gatedTieScope`. -/
def gatedArrayScope : String :=
  s!"EndToEnd.dispatcher with the assumed Array, String and Thunk contracts, {gatedTieScope}"

/-- The scope of `EndToEnd.ArgumentsArrayRuns` after its base runtime: the contracts of the `Array`,
`String` and `Thunk` calls, and the source runs from the objects that the arguments reach. -/
def argumentsArrayScope : String :=
  " with the assumed Array, String and Thunk contracts, from the objects that the arguments \
    reach, at in-place pushes only"

/-- The same array contracts and caller ties over the generated-main data runtime. -/
def headerGatedArrayScope : String :=
  s!"generated-main data runtime with the assumed Array, String and Thunk contracts, {gatedTieScope}"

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

/-- The runtime scope of `EndToEnd.CountedReachedRuns.of_array` at the runtime map
`contractArrayRuntimeOver base` (`contractReachedScope?`): the contracts of `contractArrayScope`
over `base`, at in-place pushes only, with no tie on the caller (a reached memory holds no array,
string or thunk object, `ClosureEntryReached.routeTieAt`). -/
def reachedArrayScope (base : String) : String :=
  s!"{base} with the assumed big-number, Nat arithmetic, Array, String and Thunk contracts, at \
    in-place pushes only"

/-- Whether the claim of the certified function whose refinement theorem is `refines` is, after its
leading quantifiers, `ArrayCallRefines`, `CountedArrayCallRefines`, their module forms
`ArrayModuleCallRefines` and `CountedArrayModuleCallRefines`, `ArrayContractCallRefines`,
the four plain and counted header array forms, `HeaderArrayContractCallRefines`,
the claim `ArgumentsArrayRuns` under the stated assumption, `CountedContractArrayModuleCallRefines` and
`HeaderCountedContractArrayModuleCallRefines` (the contract routes at the reads of the table) or the
claims at statics `ArrayGroundCallRefines`, `ArrayStaticCallRefines`, its module form
`ArrayStaticModuleCallRefines` and that with count steps `CountedArrayStaticModuleCallRefines` and
from the initial memory `ArrayGroundStringInitialRuns` and
`ArrayGroundValueInitialRuns`, or `ReleasedModuleCallRefines` and `HeaderReleasedModuleCallRefines`
at a flag other than `false`, the refinements whose source model has the steps of the `Array`
calls (`Source.Model.ArrayOp.Step`). -/
def claimArray (env : Environment) (refines : Name) : Bool :=
  match env.find? refines with
  | some info =>
    let claim := info.type.consumeMData.getForallBody.consumeMData
    ([`CertiLean.EndToEnd.ReleasedModuleCallRefines,
        `CertiLean.EndToEnd.HeaderReleasedModuleCallRefines].any claim.isAppOf &&
      !(claim.getArg! 0).consumeMData.isConstOf ``Bool.false) ||
    [some `CertiLean.EndToEnd.ArrayCallRefines,
      some `CertiLean.EndToEnd.CountedArrayCallRefines,
      some `CertiLean.EndToEnd.ArgumentsArrayRuns,
      some `CertiLean.EndToEnd.HeaderReadDropCallRefines,
      some `CertiLean.EndToEnd.ReadDropRoomCallRefines,
      some `CertiLean.EndToEnd.ReadDropCallRefines,
      some `CertiLean.EndToEnd.ArrayModuleCallRefines,
      some `CertiLean.EndToEnd.CountedArrayModuleCallRefines,
      some `CertiLean.EndToEnd.HeaderArrayCallRefines,
      some `CertiLean.EndToEnd.HeaderCountedArrayCallRefines,
      some `CertiLean.EndToEnd.HeaderArrayModuleCallRefines,
      some `CertiLean.EndToEnd.HeaderCountedArrayModuleCallRefines,
      some `CertiLean.EndToEnd.ArrayContractCallRefines,
      some `CertiLean.EndToEnd.HeaderArrayContractCallRefines,
      some `CertiLean.EndToEnd.CountedContractArrayModuleCallRefines,
      some `CertiLean.EndToEnd.HeaderCountedContractArrayModuleCallRefines,
      some `CertiLean.EndToEnd.ArrayGroundCallRefines,
      some `CertiLean.EndToEnd.ArrayStaticCallRefines,
      some `CertiLean.EndToEnd.ArrayGroundStringInitialRuns,
      some `CertiLean.EndToEnd.ArrayGroundValueInitialRuns,
      some `CertiLean.EndToEnd.ArrayStaticModuleCallRefines,
      some `CertiLean.EndToEnd.CountedArrayStaticModuleCallRefines].contains
        claim.getAppFn.constName?
  | none => false

/-- The end of the runtime scope of `EndToEnd.ModuleEntryClosureOwnedInitialRefines` and
`ModuleEntryClosureCountedInitialRefines` (`claimForm?`): the witness that the caller conditions
`CountsReady entry` and `EmbeddedClosureHeapRelation caller`, which stay premises of the claim,
hold at the initial memory of the program, at a source state with no object
(`ClosureHeapInitial`). -/
def closureInitialScope : String :=
  ", and the caller conditions hold at the initial memory, at a source state with no object \
    (ClosureHeapInitial)"

/-- The end of the runtime scope of `EndToEnd.ModuleEntryClosureOwnedReachedRefines`,
`ModuleEntryClosureSpinesReachedRefines` and `ModuleEntryClosureCountedReachedRefines`
(`claimForm?`): the call runs from every memory reached from the initial memory by emitted closure
placements and constructor objects (`ClosureEntryReached`), where the memory invariant is derived
under that restriction of the construction histories; from any other memory, under
the caller conditions `CountsReady entry` and `EmbeddedClosureHeapRelation caller`. -/
def closureReachedScope : String :=
  ", from every memory reached from the initial memory by emitted closure placements \
    and constructor objects (ClosureEntryReached); from any other memory, under CountsReady entry \
    and EmbeddedClosureHeapRelation caller"

/-- The end of the runtime scope of `EndToEnd.ModuleEntryClosureOwnedReachedRefines` and
`ModuleEntryClosureSpinesReachedRefines` (`claimForm?`): `closureReachedScope`, where the counts
also fit at every reached memory (`CountsFit entry`, `ClosureEntryReached.countsFit`), so from any
other memory `CountsFit entry` is a condition too. -/
def closureReachedFitScope : String :=
  ", from every memory reached from the initial memory by emitted closure placements \
    and constructor objects (ClosureEntryReached), where CountsFit entry holds; from any other \
    memory, under CountsFit entry, CountsReady entry and EmbeddedClosureHeapRelation caller"

/-- The end of the runtime scope of `EndToEnd.ModuleEntryClosureContractsReachedRefines`
(`claimForm?`): the call runs from every memory reached from the initial memory by emitted closure
placements and constructor objects (`ClosureEntryReached`), at the runtime of the ghost of the
caller's world and heap, where the counts fit and the caller world is tied to that ghost
(`ModuleEntryClosureContractsRefines.reachedRefines`); from any other memory, under the conditions
of `ModuleEntryClosureContractsRefines`. -/
def closureContractsReachedScope : String :=
  ", from every memory reached from the initial memory by emitted closure placements \
    and constructor objects (ClosureEntryReached), at the entry world and heap of that memory, \
    where CountsFit entry and MpzTied caller hold; from any other memory, under CountsFit entry, \
    CountsReady entry, EmbeddedClosureHeapRelation caller and MpzTied caller"

/-- The end of the runtime scope of `EndToEnd.ModuleEntryClosureContractsLayoutRefines`
(`claimForm?`): the call runs without `ArgumentsReady entry` when the kept arguments are laid out
as trees by emitted constructor and closure allocations from the initial memory (`InitialLayout`;
their readiness is proved, `InitialLayout.argumentsReady`, and their scalar fields are zero,
`zeroScalars`), from every memory reached with that source state (`ClosureEntryReached`), at the
entry world and heap of that memory
(`ModuleEntryClosureContractsReachedRefines.layoutRefines`); otherwise, under
`ArgumentsReady entry`, `closureContractsReachedScope`. -/
def closureContractsLayoutScope : String :=
  s!", without ArgumentsReady entry when the kept arguments are laid out as trees of emitted \
    constructor and closure allocations from the initial memory (InitialLayout; {zeroScalars}), \
    from every memory reached from the initial memory by emitted closure placements and \
    constructor objects with that source state (ClosureEntryReached), at the entry world and heap \
    of that memory, where CountsFit entry and MpzTied caller hold; under ArgumentsReady entry" ++
    closureContractsReachedScope

/-- The end of the runtime scope of `EndToEnd.ModuleEntryClosureOwnedUnkeptRefines` and
`ModuleEntryClosureSpinesUnkeptRefines` (`claimForm?`): `closureReachedFitScope` for a function
that keeps no parameter, where the arguments are ready at every reached memory
(`ModuleEntryClosureOwnedReachedRefines.unkept`), so only from any other memory
`ArgumentsReady entry` is a condition too. -/
def closureUnkeptScope : String :=
  ", from every memory reached from the initial memory by emitted closure placements \
    and constructor objects (ClosureEntryReached), where CountsFit entry holds and no parameter is \
    kept; from any other memory, under ArgumentsReady entry, CountsFit entry, CountsReady entry \
    and EmbeddedClosureHeapRelation caller"

/-- The end of the runtime scope of `EndToEnd.ModuleEntryClosureOwnedRootsRefines` and
`ModuleEntryClosureSpinesRootsRefines` (`claimForm?`): the call runs without
`ArgumentsReady entry` when the kept arguments are laid out as trees by emitted constructor and
closure allocations from the initial memory (`InitialLayout`; their readiness is proved,
`InitialLayout.argumentsReady`, and their scalar fields are zero, `zeroScalars`), from every memory
reached with that source state (`ClosureEntryReached`), and when the source state, the memory and
the kept arguments are reached together from the initial ones by emitted constructor and closure
allocations
(`ClosureRootsReached`, the premise `ClosureRootsReached entry`;
`ModuleEntryClosureOwnedReachedRefines.rootsRefines`); otherwise, under `ArgumentsReady entry`,
`closureReachedFitScope`. -/
def closureRootsScope : String :=
  s!", without ArgumentsReady entry when the kept arguments are laid out as trees of emitted \
    constructor and closure allocations from the initial memory (InitialLayout; {zeroScalars}), \
    from every memory reached from the initial memory by emitted closure placements and \
    constructor objects with that source state (ClosureEntryReached), where CountsFit entry holds, \
    and when the source state, the memory and the kept arguments are reached as roots of emitted \
    constructor and closure allocations from the initial ones (ClosureRootsReached entry; \
    {zeroScalars}); under ArgumentsReady entry" ++ closureReachedFitScope

/-- The condition on the spine parameters under which the closure claims laid out from the initial
memory run without `ParametersSpines entry` (`spineTreesScope`, `closureSpinesLine`), a hypothesis
of the claim on the arguments, which the certificate does not prove, so that the report keeps the
premise `ParametersSpines entry` (`claimForm?`): the argument
of each spine parameter is the value of one of the laid-out trees that is a spine tree at the
positions of its spine (`ParametersSpineTrees`, `CertiLean.Runtime.ArgumentTree.Spine`): a boxed
scalar below `2 ^ 32`, or a constructor object whose fields at those positions, where it has them,
are again spine trees. -/
def spineTreesCondition : String :=
  "the argument of each spine parameter is the value of one of those trees that is a boxed scalar \
    below 2^32 or a constructor object whose fields at the spine positions, where present, are \
    again such trees (ParametersSpineTrees)"

/-- The start of `closureSpinesRootsScope` and `closureContractsSpinesLayoutScope`: the call runs
without `ArgumentsReady entry` and `ParametersSpines entry` when the kept arguments are laid out as
trees from the initial memory (`InitialLayout`) and the arguments of the spine parameters are spine
trees among them (`spineTreesCondition`, `InitialLayout.parametersSpines`), from every memory
reached from the initial memory with that source state (`ClosureEntryReached`). -/
def spineTreesScope : String :=
  s!", without ArgumentsReady entry and ParametersSpines entry when the kept arguments are laid \
    out as trees of emitted constructor and closure allocations from the initial memory \
    (InitialLayout; {zeroScalars}) and {spineTreesCondition}, from every memory reached from the \
    initial memory by emitted closure placements and constructor objects with that source state \
    (ClosureEntryReached), "

/-- The end of the runtime scope of `EndToEnd.ModuleEntryClosureSpinesRootsRefines`
(`claimForm?`): `spineTreesScope` where `CountsFit entry` holds
(`ModuleEntryClosureSpinesReachedRefines.rootsRefines`); otherwise, under
`ParametersSpines entry`, `closureRootsScope`. -/
def closureSpinesRootsScope : String :=
  spineTreesScope ++ "where CountsFit entry holds; under ParametersSpines entry" ++
    closureRootsScope

/-- The end of the runtime scope of `EndToEnd.ModuleEntryClosureContractsLayoutRefines` with spine
parameters (`claimForm?`): `spineTreesScope` at the entry world and heap of that memory, where
`CountsFit entry` and `MpzTied caller` hold
(`ModuleEntryClosureContractsReachedRefines.layoutRefines`); otherwise, under
`ParametersSpines entry`, `closureContractsLayoutScope`. -/
def closureContractsSpinesLayoutScope : String :=
  spineTreesScope ++ "at the entry world and heap of that memory, where CountsFit entry and \
    MpzTied caller hold; under ParametersSpines entry" ++ closureContractsLayoutScope

/-- The runtime scope of `EndToEnd.IntArithCallRefines`, `IntArithOnceCallRefines`,
`IntArithModuleCallRefines` and `IntArithOnceModuleCallRefines`, and of
`ContractOnceClosedCellRuns` and `ContractOnceClosedCellRunsAt` over the `Int` arithmetic runtime
(`claimForm?`). -/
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

/-- The absolute-value runtime with the external Nat table enabled. -/
def natAbsCallScope : String :=
  natArithNatAbsScope ++ " and the contracts of the exported Nat runtime functions"

/-- The runtime scope of `EndToEnd.CountedDropsNatIntArithTablesModuleCallRefines`
(`claimForm?`). -/
def natIntArithScope : String :=
  "EndToEnd.dispatcher with the assumed big-number contracts, the Int arithmetic contracts and the \
    Nat arithmetic contracts"

/-- The runtime scope of `EndToEnd.Closing.Input.CountedDropsNatCallIntArithModuleCallRefines`
(`claimForm?`). -/
def natCallIntArithScope : String :=
  "EndToEnd.dispatcher with the assumed big-number contracts, the Int arithmetic contracts, the \
    Nat arithmetic contracts and the contracts of the exported Nat runtime functions"

/-- The runtime scope of `EndToEnd.HeaderIntArithCallRefines`, `HeaderIntArithOnceCallRefines` and
`HeaderCountedDropsIntArithTablesModuleCallRefines` (`claimForm?`). -/
def headerIntArithScope : String :=
  "generated-main data runtime with the assumed big-number contracts and the Int arithmetic \
    contracts"

/-- Read the runtime beneath the big-number contract layer, shared by reached and
initialized-cell claims. -/
private def contractBaseScope? (base : Expr) : Option String :=
  let headOf (expr : Expr) : Name := expr.headBeta.consumeMData.getAppFn.constName?.getD .anonymous
  let contract := "EndToEnd.dispatcher with the assumed big-number contracts"
  match headOf base with
  | `CertiLean.EndToEnd.Closing.Input.natAbsCallBase => some natAbsCallScope
  | `CertiLean.EndToEnd.dispatcher => some contract
  | `CertiLean.CompCert.V318.Concrete.Runtime.DataRuntime =>
    some "generated-main data runtime with the assumed big-number contracts"
  | `CertiLean.Tactic.Header.NatArithRun.extend =>
    base.headBeta.getAppArgs[0]?.bind fun natBase =>
      match headOf natBase with
      | `CertiLean.EndToEnd.dispatcher => some natArithScope
      | `CertiLean.CompCert.V318.Concrete.Runtime.DataRuntime => some headerNatArithScope
      | `CertiLean.Tactic.Header.IntArithRun.extend =>
        natBase.headBeta.getAppArgs[0]?.bind fun intBase =>
          if headOf intBase == `CertiLean.EndToEnd.dispatcher then some natIntArithScope
          else none
      | `CertiLean.Tactic.Header.NatAbs.extend =>
        natBase.headBeta.getAppArgs[0]?.bind fun absBase =>
          if headOf absBase == `CertiLean.Tactic.Header.IntArithRun.extend &&
              absBase.headBeta.getAppArgs[0]?.any
                (headOf · == `CertiLean.EndToEnd.dispatcher) then
            some natArithNatAbsScope
          else none
      | _ => none
  | `CertiLean.Tactic.Header.IntArithRun.extend =>
    base.headBeta.getAppArgs[0]?.bind fun intBase =>
      match headOf intBase with
      | `CertiLean.EndToEnd.dispatcher => some intArithScope
      | `CertiLean.CompCert.V318.Concrete.Runtime.DataRuntime => some headerIntArithScope
      | _ => none
  | `CertiLean.Tactic.Header.NatAbs.extend =>
    base.headBeta.getAppArgs[0]?.bind fun absBase =>
      if headOf absBase == `CertiLean.Tactic.Header.IntArithRun.extend &&
          absBase.headBeta.getAppArgs[0]?.any
            (headOf · == `CertiLean.EndToEnd.dispatcher) then
        some natAbsScope
      else none
  | `CertiLean.Tactic.Header.NatExternal.extend =>
    base.headBeta.getAppArgs[0]?.bind fun natBase =>
      match headOf natBase with
      | `CertiLean.EndToEnd.dispatcher => some natArithCallScope
      | `CertiLean.Tactic.Header.IntArithRun.extend =>
        natBase.headBeta.getAppArgs[0]?.bind fun intBase =>
          if headOf intBase == `CertiLean.EndToEnd.dispatcher then some natCallIntArithScope
          else none
      | _ => none
  | _ => none

/-- The runtime scope of the counted contract claim from the reached memories
(`EndToEnd.CountedReachedRuns` at a runtime map `runtime`, `claimForm?`), read off `runtime`
(under its binders of the entry world and heap): the scope of the counted contract claim at that
runtime, at the runtime `contractArrayRuntimeOver base` of a module with reads of the `Array`
table `reachedArrayScope` at `base`, at the layers of the Nat and the `Int` arithmetic and of the
calls of `Int.natAbs` over `EndToEnd.dispatcher` (and of the `Int` arithmetic over the
generated-main data runtime) the scope of their claims (`natIntArithScope`, `natAbsScope`,
`natArithNatAbsScope`, `headerIntArithScope`), at the layer of the calls of the exported `Nat`
runtime functions over the `Int` arithmetic over `EndToEnd.dispatcher` `natCallIntArithScope`,
`none` for a runtime map of no counted contract route. -/
def contractReachedScope? (runtime : Expr) : Option String :=
  let rec body : Expr → Expr
    | .lam _ _ inner _ => body inner
    | .mdata _ inner => body inner
    | other => other
  let headOf (expr : Expr) : Name := expr.headBeta.consumeMData.getAppFn.constName?.getD .anonymous
  let contract := "EndToEnd.dispatcher with the assumed big-number contracts"
  let inner := body runtime
  match headOf inner with
  | `CertiLean.EndToEnd.contractRuntime => some contract
  | `CertiLean.EndToEnd.natArithRuntime => some natArithScope
  | `CertiLean.EndToEnd.intArithRuntime => some intArithScope
  | `CertiLean.EndToEnd.natAbsRuntime => some natAbsScope
  | `CertiLean.CompCert.V318.Concrete.Runtime.ContractLayer.extend =>
    inner.getAppArgs[0]?.bind contractBaseScope?
  | `CertiLean.EndToEnd.contractArrayRuntimeOver =>
    inner.getAppArgs[0]?.bind fun base =>
      match headOf base with
      | `CertiLean.EndToEnd.dispatcher => some (reachedArrayScope "EndToEnd.dispatcher")
      | `CertiLean.CompCert.V318.Concrete.Runtime.DataRuntime =>
        some (reachedArrayScope "generated-main data runtime")
      | _ => none
  | _ => none

/-- The runtimes of a runtime map of the initializers of once cells (`Name → BlockAllocation → Heap →
Runtime.Interface`, `NestedCells.nameMap`): under its binder of the name, `if c = n₁ then e₁ else …`
gives each `eᵢ` and those of the rest, any other body itself. -/
private partial def cellRuntimes (map : Expr) : List Expr :=
  let rec body : Expr → Expr
    | .lam _ _ inner _ => body inner
    | .mdata _ inner => body inner
    | other => other
  let inner := body map
  if inner.isAppOfArity ``ite 5 then inner.getArg! 3 :: cellRuntimes (inner.getArg! 4)
  else [inner]

/-- The scope of the runtimes of the initializers of a claim from the once cells stored
(`EndToEnd.OnceNestedCellRuns`, `CountedNestedCellRuns`), at their runtime map `initRuntime`: the
scope of each runtime of the map (`cellRuntimes`) as for a counted contract claim
(`contractReachedScope?`), once each, after ", the initializers at "; `none` when a runtime has no
such scope. -/
def initializersScope? (initRuntime : Expr) : Option String := do
  let scopes ← (cellRuntimes initRuntime).mapM contractReachedScope?
  return ", the initializers at " ++ " and at ".intercalate scopes.eraseDups

/-- The once cells whose initializers run by the hypothesis of a claim
(`EndToEnd.FilledCellRuns` with the arguments `arguments`), in the order of these runs: the
closed terms of its table `units`. None when the table is not readable or empty: the report then
does not classify the claim (`claimForm?`), rather than leave the hypothesis out. -/
def initializerCells? (env : Environment) (arguments : Array Expr) : Option (Array Name) := do
  let table := (← arguments[7]?).consumeMData
  let table := match table.constName?.bind env.find? with
    | some (.defnInfo info) => info.value.consumeMData
    | _ => table
  let (_, units) ← table.listLit?
  let cells ← units.toArray.mapM fun unit => do
    let unit := unit.consumeMData
    guard (unit.isAppOf ``CertiLean.CompCert.V318.Concrete.Runtime.CellUnit.mk)
    -- `CellUnit.cell` is the first field.
    let cell := (← unit.getAppArgs[0]?).consumeMData
    guard (cell.isAppOfArity ``Prod.mk 4)
    (cell.getArg! 2).consumeMData.name?
  guard !cells.isEmpty
  return cells

/-- The scope of the claim of a simple ground declaration (`ToClight.GroundRefines`): the static
object graph of its global in the initial memory of the program, and every run of its body in the
closed source semantics of the recording over the modeled externs. -/
def groundRefinesScope : String :=
  "the initial memory of the program and every run of the body in the closed source semantics of \
    the recording"

/-- What the report states of the claim of a certified function: the premises of its statement
(the plain report's lines `  premise: ...`, the JSON field `premises`), its runtime scope (the
JSON field `level1Scope`) and, for a claim from the memories reached from an initial memory, those
memories with every premise at any other memory (`reachedLines`, `reachedFields`). -/
structure ClaimForm where
  /-- The premises of the claim, as the report names them. -/
  premises : Array String
  /-- The runtime scope of the claim. -/
  scope : String
  /-- The reached memories of the claim and its premises at any other memory, none for a claim
  that is not from the reached memories. -/
  reached? : Option ReachedMemories

/-- What a claim of the counted route from filled once cells states of its function after the
initializers: its premises, its runtime scope, and whether each constructor object is placed there with
all its scalar fields (the switch `scalars`). `head` is the head of the claim and `arguments` are its
arguments. `CountedFilledCellRuns` and `CountedEvaluatedCellRuns` are for a module without closures;
the last argument of `FilledCellRuns` and `EvaluatedCellRuns` is the statement (`EndToEnd.AfterCells`).
`AfterCells.tables` and `AfterCells.built` have no premise, and `AfterCells.closures` has that of a
module that applies closures (`nestedClosuresPremise`). None for another statement and over another base
runtime than that of the counted route. -/
def afterCellsForm? (env : Environment) (head : Name) (arguments : Array Expr) :
    Option (Array String × String × Bool) := do
  let base ← arguments[0]?
  guard (base.find? (·.isConstOf ``CertiLean.EndToEnd.routeBase)).isSome
  let externs := hasExternBase base
  let scalars (head : Name) (arguments : Array Expr) : Bool :=
    (binderIndex? env head `scalars).any fun index => arguments[index]?.any switchOn
  if [``CertiLean.EndToEnd.CountedFilledCellRuns,
      ``CertiLean.EndToEnd.CountedEvaluatedCellRuns].contains head then
    return (#[], routeScope externs, scalars head arguments)
  let after := (← arguments.back?).consumeMData
  let form ← after.getAppFn.constName?
  let scalars := scalars form after.getAppArgs
  if form == ``CertiLean.EndToEnd.AfterCells.closures then
    return (#[nestedClosuresPremise], routeClosuresScope externs, scalars)
  guard ([``CertiLean.EndToEnd.AfterCells.tables, ``CertiLean.EndToEnd.AfterCells.built].contains form)
  return (#[], routeScope externs, scalars)

/--
The premises and the runtime scope of a claim whose statement is `type`, read from the head of the
statement after its leading binders, never from the fragment or a route's name, and none for a
head that certify does not classify (the report then says the claim is unclassified, never that
it has no premises). An entry is `head: premises; scope`, where `entry` names a premise of the
entry state of the call and `caller` one of the caller world, and `<runtime>` is the runtime
interface of the statement (`every runtime interface` when the theorem binds it,
`EndToEnd.dispatcher` at `dispatcher program`, else `runtime <head>`):
- `Refines`: none (its contract on the source primitives has a proved instance: the fragment
  contracts by `Fragment.contract_literalPrimitives`, the byte laws `ByteTagSound` at the source
  model by `Source.Model.prims_byteTagSound`); every runtime interface. `ObjectRefines`: none;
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
  `CountedDropsNatArithModuleInitialRuns`, `HeaderCountedDropsNatArithModuleInitialRuns`,
  `CountedDropsNatCallModuleInitialRuns`, `CountedDropsNatIntArithModuleInitialRuns` and
  `CountedDropsNatCallIntArithModuleInitialRuns`, at the scope of the claim from every caller
  below, then `, from the initial memory and the empty source heap`.
- `EntryCountedStaticInitialRuns`, `ModuleEntryCountedStaticInitialRunsWith` (a counted claim from
  the initial memory and the source heap of the statics of a table): at a table with no entries the
  claim from the empty source heap, with its premise and scope; otherwise `source heap = the
  statics of the table at the entry` (an object argument is then the address of a static of the
  table); `EndToEnd.dispatcher`, respectively `<runtime>`, then `, from the initial memory and the
  source heap of the statics of the table`.
- `CountedReachedRuns` at a runtime map `runtime` and a premise `pre` on the arguments (a counted
  claim from every memory reached from the initial memory by emitted closure placements and
  constructor objects): none at
  `fun _ _ => True`, `countedBigArguments caller arguments` at `countedBigArguments P name` (a
  claim of a module with checked drops), `countedBigArgumentsAt marks caller arguments` at
  `countedBigArgumentsAt P marks name` (the same with reads of the `Array` table), `SourceReps caller
  arguments` at `Runtime.SourceReps types` (each of these claims when the body drops or passes only
  parameters of source type `Nat` or `Int`), `DeepParams caller
  arguments` at `deepSetsArguments P deep name` (a claim of a module with projected parameter
  fields), `ParametersShaped entry` (none at the empty shape context), `ParametersRepresent entry`
  or `ParametersOfTypes entry` at a premise of that head on the source heap (a shaped counted
  claim), none at `ArgumentsRepresent` (a claim `m_assumed` under the stated
  assumption that the arguments represent Lean values of the parameter types, which the report
  lists in `assumptions`, `Tactic.Certify.Assumed.add?`); at a constant map `fun _ _ => r` (a
  counted claim at the runtime `r`) `<runtime>` of `r`, otherwise (a counted contract claim or a
  claim with checked drops at the runtime of the ghost of the caller's world and heap) the scope
  of the counted contract claim at `runtime` (`contractReachedScope?`); then
  `countedReachedScope`, at the runtime
  `contractArrayRuntimeOver base` followed by ` and ` and `readPremise`, in the model
  `releasedPrimitives arrays` by `releasedPremises arrays`, and in a model without the calls of the
  `Array` table by its own name (the counted route) by `routeTiePremise`, at `routeScope`, with the
  contracts of the tables at a base `externBase` (`hasExternBase`). A runtime map or a
  premise of no such form is unclassified. `ScalarEntry declaration claim` at the same claim from
  the initial memory of the program (`CountedReachedInitialRuns`, with the same arguments): the
  premises of `pre`; the scope of `runtime` then `, from the initial memory and the empty source
  heap`.
- `CountedStaticReachedRuns` at a runtime map `runtime`, a caller premise `warm` and a premise `pre`
  on the arguments (a claim of a module with checked drops and reads of a table of statics or once
  cells from every memory reached from an initial world with statics): the conjuncts of `warm`
  (`warmPremises`; `StaticValues.PlacedAt caller` and `OnceStatics.Warm caller` at
  `Closing.TablesWarm`), then `countedBigArguments caller arguments` at `countedBigArguments P
  name`, `SourceReps caller arguments` at `Runtime.SourceReps types` or `countedBigArgumentsAt marks
  caller arguments` at `countedBigArgumentsAt P marks name`, nothing at the premise `True`
  (`CountedStaticReachedRuns.of_repsNil`) and at the assumption `ArgumentsRepresent`
  (`Tactic.Certify.Assumed.add?`), `ParametersShaped entry` at `ParametersShaped shapes` (none
  at the empty shape context; the shaped members of a module with once reads,
  `ContractOnceShapedModuleCallRefinesOver.staticReachedRuns`); the scope of the counted contract
  claim at `runtime` (`contractReachedScope?`) then `staticReachedScope`; at the runtime
  `contractArrayRuntimeOver base` (the counted route) `routeScope`, with `routeTiePremise` too at any
  other memory. A runtime map or a premise of no such form is unclassified.
  `CountedStaticReachedRunsAt` (that claim at one code map, with no premise on the arguments and a
  caller premise on the source state too, for a module of the counted route that builds or applies
  closures or reads scalar fields): the same, with `scalarsPremise` at `ScalarsFilled` and with
  `routeClosuresScope` at the runtime of nested applications (`nestedRouteBase`), which is the
  runtime of a module that applies closures.
  At the caller premise `AtComplete program codes warm`: the conjuncts of `warm`, and
  `completeReachedScopeUnder` in place of `staticReachedScope`.
- `CountedClosedCellRuns` and `CountedNestedCellRuns` at a runtime map `runtime` and a premise `pre`
  on the arguments, the last one (that claim at a memory reached from an initial world with statics
  by the stores of the once cells, where the tables are warm at the values the initializers of the
  cells return, those that read cells included): the premises of
  `pre` as for `CountedStaticReachedRuns`, and no caller premise; the scope of the counted
  contract claim at `runtime` (`contractReachedScope?`) then `cellsReachedScope`, and for
  `CountedNestedCellRuns` then the scopes of the runtimes of the initializers at its runtime map
  `initRuntime`, the third argument (`initializersScope?`).
- `CountedFilledCellRuns` and `FilledCellRuns` over the base runtime of the counted route (the claim
  `f.certified.refines_initial_cells` of that route, for all terminating source runs of the
  initializers of its once cells): the premises of `afterCellsForm?`, none but for a module that
  applies closures; its scope then `filledCellsScope`, which names the
  steps from the filled memory when the claim is at `scalars = true`. The runs of the
  initializers are a hypothesis of another kind than a premise on the caller, so the report has them
  in a field of their own, `initializersRun`, with the cells (`initializersRun`).
- `StaticModuleRunsAt` over the base runtime of the counted route or that of nested applications
  (the claim `f.certified.refines_initial_statics` of that route, for a module that reads closed
  terms and no once cell): no premise; `routeScope`, or `routeClosuresScope` at the runtime of
  nested applications (`nestedRouteBase`), then `staticObjectsScope`.
- `CountedEvaluatedCellRuns` and `EvaluatedCellRuns` (the same claim with one source run of the
  initializers, which certify evaluates): the same premises and no such hypothesis; the same scope
  then `evaluatedCellsScope`.
- `ShapedCallRefines`, `ShapedModuleCallRefines`: `ParametersShaped entry`;
  `FieldShapedCallRefines` also `ParametersClaimed entry`; `CountedShapedCallRefines`,
  `CountedShapedModuleCallRefines` also `CountsReady entry`; `ScalarShapedCallRefines` also
  `ParametersClaimed entry` and `ScalarHeapReady caller` (the caller memory relates the scalar
  and `size_t` areas of every constructor object of the source heap);
  `CountedScalarShapedCallRefines`, `CountedScalarShapedModuleCallRefines` also `CountsReady entry`
  and `ScalarHeapReady caller`; `CountedScalarShapedStaticReachedAt` (those claims from the
  memories reached from an initial world with statics, `f.certified.refines_reached`): those but
  `CountsReady entry`, then `staticReachedScope` after `<runtime>`;
  `ScalarShapedCallRefinesWith` the same as `ScalarShapedCallRefines`, and at `counted = true`
  also `CountsReady caller`; `<runtime>`. On these heads, their typed forms below and the contract
  heads with a shape context, the empty shape context `fun _ => none` has no
  `ParametersShaped entry` and the empty claim context `fun _ => []` no `ParametersClaimed entry`
  (`emptyContext`): every argument list meets them.
- `TypedModuleCallRefines` (the typed claim of the shaped route): `ParametersRepresent entry`, at
  every type context: the theorems that certify proves with the claim show that the layouts of a
  local cover the tags of its type, but no theorem shows that they are the layouts (the field
  counts included) that Lean's code generator gives the values of that type, so the premise is
  never dropped; `<runtime>`. `CountedTypedCallRefines`, `CountedTypedModuleCallRefines` (the typed claims of
  the counted shaped route): the same, and `CountsReady entry`. `FieldTypedCallRefines`: the same,
  and `ParametersClaimed entry`; `ScalarTypedCallRefinesWith`: the same, `ParametersClaimed entry`,
  `ScalarHeapReady caller` and, at `counted = true`, `CountsReady caller`.
- `TableTypedModuleCallRefines` (the typed claim of the shaped route over a type table):
  `ParametersOfTypes entry`, at every type table: no theorem shows that the table and the type
  indices of the parameters give exactly the values that Lean's code generator makes of the
  parameters' types (the recursive fields included), so the premise is never dropped;
  `<runtime>`. `CountedTableTypedCallRefines`, `CountedTableTypedModuleCallRefines`: the same, and
  `CountsReady entry`.
- `ArgumentsModuleCallRefines` (those two typed claims under the stated assumption
  `ArgumentsRepresent`, `f.certified.typed_assumed`): none; `<runtime>`.
- `ArgumentsArrayRuns` (the claims of the array route under the stated assumption
  `ArgumentObjectsRepresented`, `f.certified.refines_assumed`): none; the scope of its base runtime
  then `argumentsArrayScope`; unclassified at another runtime than `arrayRuntime` and
  `headerArrayRuntime`.
- `ArgumentsCountedRefines`: `ArgumentsReady entry`, `CountsReady entry`; `<runtime> from callers
  whose arguments are ArgumentsReady and whose memory is CountsReady at the headroom: saturated
  objects and single-threaded constructors only, one thread`. `TaggedArgumentsCountedRefines` (a
  body of object `cases`): also `ConstructorsTagged entry` (every local and every object field of
  a constructor object of the entered frame holds a constructor value) and
  `ObjectTagDiscriminant arguments`; the same scope, of constructor values in such a frame.
  `ArgumentsCountedStaticReachedAt` and `TaggedArgumentsCountedStaticReachedAt` (the same claims
  from the memories reached from an initial world with statics, `f.certified.refines_reached`):
  those but `CountsReady entry`; the same scope without the counts of the caller memory, then
  `staticReachedScope`.
- `StaticsCountedRefines`: `StaticValues.PlacedAt caller` (unless the table of statics has no
  entries) and `OnceStatics.Warm caller` (unless the table of once cells has none), the conjuncts
  of its caller premise, then `CountedArgumentsReady entry`, `Persistent statics entry` (the value
  of every static and every once cell is persistent), `CountsReady entry`; `<runtime>`.
  `TaggedStaticsCountedRefines` (a body of object `cases`): also
  `ConstructorsTagged entry` and `ObjectTagDiscriminant arguments`.
  `StaticsCountedStaticReachedAt` and `TaggedStaticsCountedStaticReachedAt` (the counted statics
  claims from the memories reached from an initial world with statics,
  `f.certified.refines_reached`): those of `StaticsCountedRefines` and `TaggedStaticsCountedRefines`
  but `CountsReady entry`; `<runtime>` then `staticReachedScope`.
- `ModuleEntryClosureCountedRefinesWith`: `CountsReady entry`,
  `EmbeddedClosureHeapRelation caller` (the caller memory relates every closure object to its
  block, `ClosureCountedCallRun`); `ModuleEntryClosureOwnedRefines` also, first,
  `ArgumentsReady entry` (at the kept parameters) and `CountsFit entry`; `<runtime>`.
  `ModuleEntryClosureSpinesRefines`: those of `ModuleEntryClosureOwnedRefines` and, after
  `CountsFit entry`, `ParametersSpines entry` (the argument of each parameter with spine
  positions is a spine value at them); `<runtime>`. `ModuleEntryClosureSpinesRefinesTo` (the
  same run, back to a memory with the counts and the closure blocks): the same premises.
  `ModuleEntryClosureContractsRefines` (for
  every entry world and entry heap, at the runtime with the contracts of the slow paths): those
  of `ModuleEntryClosureSpinesRefines` and, last, `MpzTied caller` (the caller world is tied to
  the ghost of the entry world and heap); `<runtime>`.
  `ModuleEntryClosureContractsReachedRefines` (that claim, and the same run from every reached
  memory at the runtime of the ghost of its world and heap,
  `ModuleEntryClosureContractsRefines.reachedRefines`): `ArgumentsReady entry` and
  `ParametersSpines entry`; `<runtime>`, then `closureContractsReachedScope`.
  `ModuleEntryClosureContractsLayoutRefines` (that claim, and the same run at kept arguments laid
  out from the initial memory, `ModuleEntryClosureContractsReachedRefines.layoutRefines`): those
  of that claim without `ArgumentsReady entry`, which `InitialLayout.argumentsReady` proves there,
  and without `ParametersSpines entry` when the spine list is empty (`emptyList`; at `[]` it holds
  of all arguments, `ModuleEntryClosureContractsLayoutRefines.nilRun`); `<runtime>`, then
  `closureContractsLayoutScope`, which the report prints as the reached memories `InitialLayout`
  (`ReachedMemories.layout` with `MpzTied caller`), and the conditions of the first part at any
  other memory. With spines, `ParametersSpines entry` stays a premise: the run at the initial
  layout takes instead the hypothesis that the arguments of the spine parameters are spine trees
  of the layout (`ParametersSpineTrees`, from which `InitialLayout.parametersSpines` gives
  `ParametersSpines entry`), a condition on the arguments that the certificate does not prove;
  the scope is then `closureContractsSpinesLayoutScope`.
  `ModuleEntryClosureOwnedInitialRefines` (the run from every memory with the counts and the
  closure blocks back to one, and the initial memory of the program has a source state with both):
  those of `ModuleEntryClosureOwnedRefines`, as the caller still needs the counts and the closure
  blocks; `<runtime>`, then `closureInitialScope`, which names the witness that these conditions
  hold at the initial memory (at an empty source heap: it is no call with closure arguments placed
  in the initial memory).
  `ModuleEntryClosureSpinesInitialRefines` (the same for `ModuleEntryClosureSpinesRefinesTo`):
  those of `ModuleEntryClosureSpinesRefines`; the same scope.
  `ModuleEntryClosureCountedInitialRefines` (the same for a body without owned releases): those of
  `ModuleEntryClosureCountedRefinesWith`; the same scope.
  `ModuleEntryClosureOwnedReachedRefines`, `ModuleEntryClosureSpinesReachedRefines` and
  `ModuleEntryClosureCountedReachedRefines` (the initial claim, and the same run from every memory
  reached from the initial memory by emitted closure placements and constructor objects,
  `ClosureEntryReached`, where a
  theorem gives the counts and the closure blocks, `ClosureReachedRun.of_callRun`): those of the
  initial claim without `CountsReady entry` and `EmbeddedClosureHeapRelation caller`, and for the
  owned and spine forms without `CountsFit entry` (`ClosureEntryReached.countsFit`);
  `<runtime>`, then `closureReachedScope` (counted) or `closureReachedFitScope` (owned, spines),
  which names the memories of the run and keeps the conditions at any other memory.
  `ModuleEntryClosureOwnedUnkeptRefines` and `ModuleEntryClosureSpinesUnkeptRefines` (the owned
  and spine forms for a function that keeps no parameter,
  `ModuleEntryClosureOwnedReachedRefines.unkept`): those of the reached claim without
  `ArgumentsReady entry`; `<runtime>`, then `closureUnkeptScope`.
  `ModuleEntryClosureOwnedRootsRefines` and `ModuleEntryClosureSpinesRootsRefines` (the owned
  and spine forms for a function that keeps a parameter,
  `ModuleEntryClosureOwnedReachedRefines.rootsRefines`): those of the reached claim without
  `ArgumentsReady entry`, which its last part proves for kept arguments laid out from the initial
  memory (`InitialLayout.argumentsReady`); `<runtime>`, then `closureRootsScope`, with the run
  from kept arguments laid out by emitted allocations from the initial memory, which the report
  prints as the reached memories `InitialLayout` (`ReachedMemories.layout`), and the conditions of
  the first part, the claim of `ModuleEntryClosureOwnedReachedRefines`, at any other memory; the
  spine form with the premise `ParametersSpines entry`: its run at the initial layout takes instead
  the hypothesis that the arguments of the spine parameters are spine trees of the layout
  (`ParametersSpineTrees`, from which `InitialLayout.parametersSpines` gives
  `ParametersSpines entry`), a condition on the arguments that the certificate does not prove,
  with the scope `closureSpinesRootsScope`.
- `Closing.Replicated.Runs` requires no caller resources. It runs the array, record and
  forwarding initializers and publishes each result before invoking the warm reader.
- `Closing.TaggedPublication.Runs` checks two initializers and their publication stores from
  the initial memory of the program before invoking the warm reader.
- `Closing.StaticPublication` has no caller premises. It supplies the warm reader after
  running its initializer on the initial memory and storing the returned static pointer.
  The source treats the static as opaque. The three publication stores exclude lock acquisition.
- `GroundCallRefines`: `GroundStatics.Placed caller`; `StaticCallRefines`:
  `StaticValues.Placed caller`; `StaticCallRefinesAt`: `StaticValues.PlacedAt caller` (the global
  of each static holds a value of the IR type of the signature of its name); `OnceCallRefines`:
  `OnceStatics.Warm caller`; `OnceNestedCellRuns` (the claim `f.certified.refines_initial_cells`
  of the once route, from the initial memory with the values of the cells stored, whose
  initializers read other once cells, each run by its own claim): none; `<dispatcher>, from the
  initial memory with each once cell holding the value its initializer computes from the cells it
  reads`, then the scopes of the runtimes of the initializers at its runtime map `initRuntime`,
  the third argument (`initializersScope?`); `OnceInitialRefines` with no binder (the claim
  `f.certified.refines_initial_closed` of the once route, from the initial memory of the program,
  where the once cells read are cold or warm, at the stored values of its closed terms): none;
  `EndToEnd.onceColdDispatcher, from the initial memory of the program` (with binders, the claim
  `refines_initial` under the premises of its reads, which `claimOnceInitial?` reports: not
  classified); `OnceInitialRefinesAt` with no binder (the claim
  `f.certified.refines_initial_nested` of the once route, whose initializers read other once
  cells): none; `EndToEnd.onceColdDispatcherAt, from the initial memory of the program`;
  `OnceObjectInitialRefines` with no binder (the claim `f.certified.refines_initial_closed` of the
  once route at an object once read, from the initial memory of the program, at every stored
  object of the IR type of the read): none; `EndToEnd.onceColdDispatcher, from the initial memory
  of the program`; `OnceObjectNestedRefines` with no binder at a literal depth: the stored
  values at the declared cells are objects of their IR types. The run at `onceColdDispatcherAt`
  matches a terminating source run at the declared depth, not an unconditional return;
  `OnceObjectScalarRefines` with no binder at a literal depth (the claim
  `f.certified.refines_initial_nested` of an object once read whose initializers box a scalar once
  read): the stored values at the declared object cells are objects of their IR types; the same
  scope at the fixed stored values of the claim at its scalar cells;
  `OnceCellsCallRefinesWarm` (the claim `f.certified.refines_static_closed` of the once route at an
  object once read of a closed term whose initializer reads ground statics, with the cell cold or
  warm): the conjuncts of its caller premise (`warmPremises`, `StaticValues.Placed caller`), then
  its binders on the stored value `value c` of the closed term `c` (its IR type `τ`, an object)
  and on the values of the statics (each a tagged scalar); `EndToEnd.onceColdDispatcher, with the
  once cell read cold or warm`;
  `WarmCallRefines`: the conjuncts of its caller premise
  (`warmPremises`); `WarmCountedRefines` (a body with nonpersistent increments): these and
  `CountsReady entry`; all `EndToEnd.dispatcher`. `WarmCountedRefinesAt`: those of
  `WarmCountedRefines`; `<runtime>`. `WarmCountedStaticReachedAt` (the counted warm claim from
  the memories reached from an initial world with statics, `f.certified.refines_reached`): those of
  `WarmCallRefines`; `<runtime>` then `staticReachedScope`. `Closing.WarmModuleCallRefinesAt`: the
  conjuncts
  of its premise `warm` (`warmPremises`; `StaticValues.PlacedAt caller` and
  `OnceStatics.Warm caller` at `Closing.TablesWarm`); `<runtime>`.
  `Closing.WarmModuleCountedRefinesAt`: those of `Closing.WarmModuleCallRefinesAt` and
  `CountsReady entry`; `<runtime>`. `Closing.WarmModuleCountedStaticReachedAt` (the counted module
  claim from the memories reached from an initial world with statics,
  `f.certified.refines_reached`): those of `Closing.WarmModuleCallRefinesAt`; `<runtime>` then
  `staticReachedScope`. `Closing.WarmModuleValueInitialRuns` (the claim of
  `Closing.WarmModuleCallRefinesAt` with no once cell, from the initial memory and the initial
  source state with the objects of the statics): none; `<runtime>, from the initial memory and the
  initial source state`. The counted form `Closing.WarmModuleCountedInitialRuns` supplies the
  initial source heap of checked closure statics with only boxed scalar captures and has no caller
  premises. `Closing.WarmModuleClosedCellRuns` (the claim of
  `Closing.WarmModuleCallRefinesAt` with scalar once cells, from the initial memory with the
  value of each cell stored, paired with `OnceInitRefines` of its initializer): none; `<runtime>,
  from the initial memory and the initial source state with each once cell holding the value its
  initializer returns`.
- `GroundInitialRefines`, `GroundStringInitialRefines`, `GroundStringInitialRuns`,
  `GroundConstructorInitialRefines`, `GroundConstructorInitialRuns`,
  `GroundValueConstructorInitialRuns`: none (they prove the placement); `EndToEnd.dispatcher at
  the initial memory`.
- `ContractCallRefines`, `ContractModuleCallRefines`: none; `ContractOnceCallRefines`,
  `ContractOnceModuleCallRefines`: `OnceStatics.Warm caller`; `ContractTablesModuleCallRefines`:
  `StaticValues.PlacedAt caller` and `OnceStatics.Warm caller` (`Closing.TablesWarm`);
  `ContractTablesValueInitialRuns` (the same with no once cell, from the initial memory and the
  initial source state with the objects of the statics): none, with the contract scope followed by
  `, from the initial memory and the initial source state`; `ContractOnceClosedCellRuns` (the
  claim of `ContractOnceModuleCallRefines` or `IntArithOnceModuleCallRefines` from the initial
  memory with the value of each once cell stored, paired with `OnceInitRefines` of its
  initializer): none, with the scope of its base runtime (the contract scope over
  `EndToEnd.dispatcher`, `intArithScope` over the `Int` arithmetic runtime of it, else the runtime
  text of the base) followed by `, from the initial memory and the initial source state with each
  once cell holding the value its initializer returns`; `ContractOnceClosedCellRunsAt` (the same
  run, paired with `OnceInitRefinesAt` of each initializer at the runtime interfaces of the
  claim): the same, followed by ` at the runtime interfaces of the claim`;
  `CountedContractCallRefines` and its module form `CountedContractModuleCallRefines`:
  `CountsReady entry` (at the caller's own world the
  tie of its premise `WithCounts 0 (MpzTied ...)` holds, `MpzGhost.withCounts_withWord`);
  `CountedDropsModuleCallRefines`: `CountsReady entry` and `countedBigArguments caller arguments`
  (every heap argument at a parameter that the body drops or passes to a call of the module is a
  big number); `CountedDropsTablesModuleCallRefines`: `StaticValues.PlacedAt caller`,
  `OnceStatics.Warm caller` (`Closing.TablesWarm`), `CountsReady entry` and
  `countedBigArguments caller arguments`; `CountedMarkedTablesModuleCallRefines`: those premises
  with `countedBigArgumentsAt marks caller arguments`, big arguments at the marked positions only,
  for `countedBigArguments caller arguments`; `DeepSetsModuleCallRefines`: `CountsReady entry` and `DeepParams caller arguments`
  (every heap argument at a parameter of depth `0` in the claim's lists is a big number, and at a
  parameter of depth `k + 1` a constructor object whose heap fields have depth `k`); all
  `EndToEnd.dispatcher with the assumed big-number contracts`.
  `ContractCallRefinesTied`, `ContractModuleCallRefinesTied`: none; the same at
  `dispatcher program`, else `statement <head> at <runtime>`.
- `HeaderContractCallRefines`, `HeaderContractModuleCallRefines`: none;
  `HeaderContractOnceCallRefines`, `HeaderContractOnceModuleCallRefines`: `OnceStatics.Warm caller`;
  `HeaderContractOnceShapedModuleCallRefines` (the same module with members that have an object
  `cases` on a parameter): `ParametersShaped entry` (none at the empty shape context),
  `CountsReady caller` and `MpzTied caller` (its run is a `ClightCallRunAtWarm` at `WithCounts 0`
  of the tie, from every caller world that extends the entry world: the counts and the tie are
  both caller premises at every context and table), `OnceStatics.Warm caller` (none at a table of
  once cells with no cell, `OnceStatics.warm_nil`);
  `HeaderCountedContractModuleCallRefines`: `CountsReady entry`;
  `HeaderCountedDropsModuleCallRefines`: `CountsReady entry` and
  `countedBigArguments caller arguments`; `HeaderDeepSetsModuleCallRefines`: `CountsReady entry` and
  `DeepParams caller arguments`; `CoveredContractCallRefines`:
  `CoveredFact entry` (the owned parameters are covered), `CountsReady caller`, its room for a
  new object `1 + (headroom + budget) < 2 ^ 31`, `MpzTied caller`
  (the ghost of the entry world and heap ties the caller memory);
  `HeaderContractShapedCallRefines` (a body with self calls in tail position) and its module form
  `HeaderContractShapedModuleCallRefines` (a wrapper of a join body with comparison calls):
  `ParametersShaped entry`, `CountsReady caller`, `MpzTied caller`;
  `HeaderContractScalarShapedCallRefines` (a join body with comparison calls and scalar field
  reads): the same, then `ScalarHeapReady caller`;
  `HeaderContractMemberCallRefines` (a join body with comparison calls and calls of members of
  its module, and those members): `ParametersShaped entry`, `ParametersClaimed entry` unless its
  claim context (at 2) is empty, `CountsReady caller`, `MpzTied caller`, `ScalarHeapReady caller`;
  `HeaderContractWarmShapedCallRefines` (a shaped body that reads ground statics or once cells):
  the same, then `StaticValues.PlacedAt caller` unless its statics (at 4) are `[]` and
  `OnceStatics.Warm caller` unless its cells (at 5) are `[]`;
  `HeaderWarmShapedStaticInitialRuns` (that body at ground statics and no once cell, from the
  initial memory of the program): `ParametersShaped entry` unless its shape context (at 5) is
  empty, with `, from the initial memory of the program` after the scope;
  `HeaderContractTypedCallRefines` (its typed claim): `ParametersOfTypes entry` (at every type
  table, as for `TableTypedModuleCallRefines`), `CountsReady caller`, `MpzTied caller`; all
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
  `HeaderNatArithShapedCallRefines` (a join body with Nat arithmetic calls) and its module form
  `HeaderNatArithShapedModuleCallRefines` (a wrapper of such a body): `ParametersShaped
  entry` (none at the empty shape context), `CountsReady caller`, `MpzTied caller`;
  `HeaderNatArithScalarShapedCallRefines` (a join body with Nat arithmetic calls and scalar field
  reads): the same, then `ScalarHeapReady caller`;
  `HeaderCountedNatArithModuleCallRefines`: `CountsReady entry`;
  `HeaderCountedDropsNatArithModuleCallRefines`: `CountsReady entry` and
  `countedBigArguments caller arguments`; `HeaderCountedDropsNatArithScalarCallRefines` (with
  field reads in front): the same, then `ScalarHeapReady caller`;
  `HeaderDeepSetsNatArithModuleCallRefines`:
  `CountsReady entry` and `DeepParams caller arguments`; all
  `headerNatArithScope`.
  `CountedNatArithOnceModuleCallRefines` (`natArithScope`) and
  `HeaderCountedNatArithOnceModuleCallRefines` (`headerNatArithScope`): `OnceStatics.Warm caller`
  and `CountsReady entry`.
- `IntArithCallRefines`, `IntArithModuleCallRefines`: none; `IntArithOnceCallRefines`,
  `IntArithOnceModuleCallRefines`: `OnceStatics.Warm caller`; `CountedIntArithCallRefines`:
  `CountsReady entry`; `Closing.Input.CountedDropsIntArithModuleCallRefines`: `CountsReady entry`
  and `countedBigArguments caller arguments`; `CountedDropsIntArithTablesModuleCallRefines`:
  `StaticValues.PlacedAt caller`, `OnceStatics.Warm caller` (`Closing.TablesWarm`),
  `CountsReady entry` and `countedBigArguments caller arguments`; all `intArithScope`.
  `HeaderIntArithCallRefines`: none; `HeaderIntArithOnceCallRefines`: `OnceStatics.Warm caller`;
  `HeaderCountedDropsIntArithTablesModuleCallRefines`: the premises of
  `CountedDropsIntArithTablesModuleCallRefines`; all `headerIntArithScope`.
  `CountedMarkedIntArithTablesModuleCallRefines` (`intArithScope`) and
  `HeaderCountedMarkedIntArithTablesModuleCallRefines` (`headerIntArithScope`): those premises
  with `countedBigArgumentsAt marks caller arguments`, big arguments at the marked positions
  only, for `countedBigArguments caller arguments`.
  `CountedNatAbsCallRefines`: `CountsReady entry`;
  `CountedDropsNatAbsTablesModuleCallRefines`: `StaticValues.PlacedAt caller`,
  `OnceStatics.Warm caller` (`Closing.TablesWarm`), `CountsReady entry` and
  `countedBigArguments caller arguments`; both `natAbsScope`.
  `CountedDropsNatArithNatAbsTablesModuleCallRefines`: the premises of
  `CountedDropsNatAbsTablesModuleCallRefines`; `natArithNatAbsScope`.
  `CountedDropsNatIntArithTablesModuleCallRefines`: the premises of
  `CountedDropsNatAbsTablesModuleCallRefines`; `natIntArithScope`.
  `Closing.Input.CountedDropsNatIntArithModuleCallRefines` (`natIntArithScope`) and
  `Closing.Input.CountedDropsNatCallIntArithModuleCallRefines` (with the calls of the table of the
  exported `Nat` runtime functions, `natCallIntArithScope`): `CountsReady entry` and
  `countedBigArguments caller arguments`.
- `ArrayCallRefines`: `gatedArrayPremises` (the caller world ties its array objects to memory,
  its string objects in a program that defines a `String` or `Thunk` extern and its forced thunk
  objects in a program that defines `lean_thunk_get_own`, at the entry and to the return);
  `gatedArrayScope`. `ArrayCallRefinesAt`: the same; `<runtime>, ` then `gatedTieScope`.
  `CountedArrayCallRefines`: `gatedArrayPremises` and `CountsReady caller` (the heap of the
  caller world encodes its counts); `gatedArrayScope`. The module forms `ArrayModuleCallRefines`,
  `CountedArrayModuleCallRefines` and `ArrayModuleCallRefinesAt`: the same as the claims of one
  body. `ArrayContractCallRefines` (the contract route at the reads of the table): `arrayPremises`
  (as for `ContractCallRefines`, the tie `MpzTied` of its ghost is no premise);
  `contractArrayScope`. `HeaderArrayContractCallRefines` (the same at the inline-closure header):
  `arrayPremises`; `headerContractArrayScope`. `CountedContractArrayModuleCallRefines` (the contract
  module route with checked drops at the reads of the table): `CountsReady entry`,
  `countedBigArgumentsAt marks caller arguments` and `readPremise`; `contractArrayScope`.
  `HeaderCountedContractArrayModuleCallRefines` (the same at the inline-closure header): those
  premises; `headerContractArrayScope`. `ReleasedModuleCallRefines` (the contract module route with
  releases of owned objects of any kind): `CountsReady entry` and `releasedPremises` at its flag,
  and no premise on the arguments; `contractArrayScope`. `HeaderReleasedModuleCallRefines` (the
  same at the inline-closure header): those premises; `headerContractArrayScope`.
  `HeaderRouteModuleCallRefines` (the counted route at the inline-closure header): `CountsReady
  entry` and `routePremises` at its switches, and no premise on the arguments; `routeScope` at its
  switch `externs`, as for the next three claims. Its switch `smallTags` is no premise: the report
  states it as a domain (`defaultArmDomains`).
  `HeaderRouteTablesModuleCallRefines` (the same with closed terms): `StaticValues.PlacedAt caller`,
  `OnceStatics.Warm caller` (`Closing.TablesWarm`) and those premises; `routeScope`.
  `HeaderRouteBuiltModuleCallRefines` (the same for a module that builds closures and applies none):
  those premises; `routeScope`. `HeaderRouteClosuresModuleCallRefines` (for a module that applies
  closures): those premises and `nestedClosuresPremise`; `routeClosuresScope`. The claims at
  statics: `ArrayGroundCallRefines`:
  `arrayPremises` and `GroundStatics.Placed caller`; `ArrayStaticCallRefines`: `arrayPremises` and
  `StaticValues.PlacedAt caller`, and the same for its module form `ArrayStaticModuleCallRefines`;
  `CountedArrayStaticModuleCallRefines` (that module form with count steps): those and
  `CountsReady caller`; all four `arrayScope`. `ArrayGroundStringInitialRuns` (from the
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
- `ByteArrayCallRefines`, `ByteArrayModuleCallRefines`: none (the MPZ tie at every ghost of the
  route and the byte array tie are in the scope); `byteArrayCallScope`.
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
  layouts (`claimsFieldLayouts`), for `CoveredJoinsEntryRefines` and
  `CoveredScalarJoinsEntryRefines` (whose conclusion also relates the scalar fields of the source
  heap to the placed memory at the entry); for
  `CoveredEntryRefinesWarm`
  and `CoveredEntryRefinesWarmFrom`, the claims of the covered read route, after its typing hypothesis, `ImageUnshared entry` and the
  conjuncts of its caller premise (`StaticValues.PlacedAt caller` and `OnceStatics.Warm caller`
  at `Closing.TablesWarm`); `coveredScope`, and `coveredFromScope` for
  `CoveredEntryRefinesWarmFrom`. For `ReadCallRefines true`, the claim of the owned
  reads of the covered read route, after its typing hypothesis: `Persistent statics entry`,
  `Invariant.Entry entry`, `ChildrenPresent entry`, `CascadeHeap entry`,
  `ArgumentsAllocated entry`, `ParametersTyped entry`, `CountsReady entry` and the conjuncts of its
  caller premise; `readScope`. For `ReadCallReached true` (the same claim from the memories
  reached from an initial world with statics, `f.certified.refines_reached`): those but
  `CountsReady entry`; `readScope` then `staticReachedScope`.
- `OwnedBigCallRefinesFromAtPrims room 0` (the claim `f.certified.owned_big` of the linked drops
  route at the owned locals beside the big numbers, from a room for the increments of the body):
  `OwnedLocalsReady entry` (the owned parameters outside the big numbers are owned locals),
  `DropsBig entry` (the big-number parameters that hold heap addresses read big numbers),
  `CountsReady <room> caller` (the counts of the caller world have room for `room` increments) and
  `MpzTied caller`; `<runtime>` of its base runtime, then ` with the assumed big-number contracts`.
  It is a claim at level (1) under these premises. The claim `OwnedBigCallRefinesAtPrims` at the
  room `0` has no entry.

At the heads above whose caller premise is `Closing.TablesWarm` over the arguments of their
binders `pointers` and `cells` (`ContractTablesModuleCallRefines` and the
`...TablesModuleCallRefines` heads of the drops, arithmetic and marked routes),
`StaticValues.PlacedAt caller` is left out when `pointers` is `[]` (`StaticValues.placed_nil`) and
`OnceStatics.Warm caller` when `cells` is `[]` (`OnceStatics.warm_nil`), as `warmPremises` does at
`Closing.WarmModuleCallRefinesAt`.
-/
def claimForm? (env : Environment) (type : Expr) : Option ClaimForm :=
  if let some (premises, scope, reached?) := coveredPremises? env type then
    some ⟨premises, scope, reached?⟩ else
  let body := type.consumeMData.getForallBody.consumeMData
  let arguments := body.getAppArgs
  let atArg (index : Nat) (premises : Array String) : Option ClaimForm :=
    arguments[index]?.map fun runtime => ⟨premises, runtimeText runtime, none⟩
  let closed (arity : Nat) (premises : Array String) (scope : String) : Option ClaimForm :=
    if type.consumeMData.isForall || arguments.size != arity then none else some ⟨premises, scope, none⟩
  let counts := #["CountsReady entry"]
  let big := "countedBigArguments caller arguments"
  let marked := "countedBigArgumentsAt marks caller arguments"
  let deep := "DeepParams caller arguments"
  -- The premises of the premise `pre` on the arguments of a claim from reached memories with
  -- table reads (`CountedStaticReachedRuns`, `CountedClosedCellRuns`).
  let prePremises? (pre : Expr) : Option (Array String) :=
    match pre.consumeMData with
    -- a body that drops and passes no parameter (`CountedStaticReachedRuns.of_repsNil`), and the
    -- shaped members of a module with once reads
    -- (`ContractOnceShapedModuleCallRefinesOver.staticReachedRuns`)
    | .lam _ _ (.lam _ _ fixed _) _ =>
        let fixed := fixed.consumeMData
        if fixed.isConstOf `True then some #[]
        else if fixed.isAppOf `CertiLean.Simulation.Concrete.Heap.ParametersShaped then
          if fixed.getAppArgs[0]?.any (emptyContext env ``Option.none) then some #[]
          else some #["ParametersShaped entry"]
        -- the claim under the stated assumption (`Tactic.Certify.Assumed.add?`)
        else if fixed.isAppOf `CertiLean.Simulation.Concrete.Heap.ArgumentsRepresent then some #[]
        else none
    | pre => match pre.getAppFn.constName? with
      | some `CertiLean.CompCert.V318.Concrete.Runtime.countedBigArguments => some #[big]
      | some `CertiLean.CompCert.V318.Concrete.Runtime.countedBigArgumentsAt => some #[marked]
      | some `CertiLean.EndToEnd.UnsharedImageEntry =>
          some #["HeapImage.WellFormed entry", "ImageUnshared entry []"]
      | some `CertiLean.Runtime.SourceReps => some #["SourceReps caller arguments"]
      | _ => none
  -- The premises of the premise `pre` on the state, the arguments and the forwarded values of the
  -- claim of a wrapper (`ClosureWrapperRootsUnder`, `AccumulatorWrapperRootsUnder`): none under
  -- the stated assumption or the forwarded spines (`ClosureWrapperRootsRefines.assumed`).
  let forwardedPremises? (pre : Expr) : Option (Array String) :=
    match pre.consumeMData with
    | .lam _ _ (.lam _ _ (.lam _ _ body _) _) _ =>
        let body := body.consumeMData
        if body.isAppOfArity ``Or 2 && body.appFn!.appArg!.consumeMData.isAppOf
            `CertiLean.Simulation.Concrete.Heap.ArgumentsRepresent then some #[]
        else none
    | _ => none
  let wrapperRootsScope := " The forwarded values selected by the loop are owned roots. " ++
    "The run starts in a heap reached by closure and constructor placements."
  let accumulatorRootsScope := " The forwarded arguments and retained caller values must be " ++
    "roots of a heap reached by closure and constructor placements."
  let head := body.getAppFn.constName?.getD Name.anonymous
  -- `ParametersShaped entry` of the shape context at `index`, and `ParametersClaimed entry` of
  -- the claim context at 5, unless the context is empty (`emptyContext`) and the binder of `head`
  -- at the index is a context (`binderTypeIs`).
  let shapedAt (index : Nat) : Array String :=
    if binderTypeIs env head index `CertiLean.Simulation.Concrete.Heap.ShapeContext &&
        arguments[index]?.any (emptyContext env ``Option.none) then #[]
    else #["ParametersShaped entry"]
  let shaped := shapedAt 4
  let claimed : Array String :=
    if binderTypeIs env head 5 `CertiLean.Simulation.Concrete.Heap.ClaimContext &&
        arguments[5]?.any (emptyContext env ``List.nil) then #[]
    else #["ParametersClaimed entry"]
  -- `CountsReady caller` unless the flag `counted` at 6 is `false`.
  let countedAt6 : Array String :=
    if binderTypeIs env head 6 ``Bool &&
        arguments[6]?.any (·.consumeMData.isConstOf ``Bool.false) then #[]
    else #["CountsReady caller"]
  let represent : Array String := #["ParametersRepresent entry"]
  let ofTypes : Array String := #["ParametersOfTypes entry"]
  let warm := #["OnceStatics.Warm caller"]
  -- `OnceStatics.Warm caller` of the once statics at `index`, unless the table has no cells
  -- (`emptyTable`), which every memory makes warm (`OnceStatics.warm_nil`), and the binder of
  -- `head` at the index is such a table (`binderTypeIs`).
  let warmAt (index : Nat) : Array String :=
    if binderTypeIs env head index ``CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics &&
        arguments[index]?.any (emptyTable env
          [(``CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.mk, 2),
            (``CertiLean.CompCert.V318.Concrete.Runtime.OnceTarget.statics, 3)]) then #[]
    else warm
  -- The caller premise of the claims beside a table of statics (at 5) and of once cells (at 6):
  -- `StaticValues.PlacedAt caller` and `OnceStatics.Warm caller`, each unless its table has no
  -- entries (`emptyTable`), which every memory satisfies (`StaticValues.placed_nil`,
  -- `OnceStatics.warm_nil`), and the binder of `head` at the index is such a table
  -- (`binderTypeIs`).
  let tables : Array String :=
    (if binderTypeIs env head 5 ``CertiLean.CompCert.V318.Concrete.Runtime.StaticValues &&
        arguments[5]?.any (emptyTable env
          [(``CertiLean.CompCert.V318.Concrete.Runtime.StaticValues.mk, 2)]) then #[]
      else #["StaticValues.PlacedAt caller"]) ++ warmAt 6
  -- The caller premise `Closing.TablesWarm members input pointers cells value` of the claims over
  -- a list of statics (the argument of the binder `pointers`) and a list of once cells (the
  -- argument of the binder `cells`): `StaticValues.PlacedAt caller` and `OnceStatics.Warm
  -- caller`, each unless its list is empty (`emptyList`): every memory places the statics of the
  -- list `[]` (`StaticValues.placed_nil`) and makes the once cells of the list `[]` warm
  -- (`OnceStatics.warm_nil`).
  let listTables : Array String :=
    let empty (binder : Name) : Bool :=
      (binderIndex? env head binder).any fun index => arguments[index]?.any (emptyList env)
    (if empty `pointers then #[] else #["StaticValues.PlacedAt caller"]) ++
      (if empty `cells then #[] else warm)
  let contract := "EndToEnd.dispatcher with the assumed big-number contracts"
  let dispatcher := "EndToEnd.dispatcher"
  -- The switch `externs` of a claim of the counted route at the inline-closure header.
  let externs := (binderIndex? env head `externs).any fun index =>
    arguments[index]?.any switchOn
  -- Whether a runtime map of the entry world and heap is `contractArrayRuntimeOver base`. Among the
  -- claims with reads of closed terms only those of the counted route have such a map.
  let overArrays (runtime : Expr) : Bool :=
    match runtime.consumeMData with
    | .lam _ _ (.lam _ _ fixed _) _ =>
        fixed.consumeMData.isAppOf `CertiLean.EndToEnd.contractArrayRuntimeOver
    | _ => false
  -- The form of a counted claim from the memories reached from an initial world with statics
  -- (`CountedStaticReachedRuns`, `CountedStaticReachedRunsAt`), at the premises on its arguments,
  -- its caller premise and its runtime map. A caller premise `AtComplete program codes warm` is
  -- `warm` at the complete memories, which the scope names.
  let staticReachedRuns (premises? : Option (Array String)) (warm? runtime? : Option Expr) :
      Option ClaimForm := do
    let held := (← warm?).consumeMData
    let complete := held.isAppOfArity `CertiLean.EndToEnd.AtComplete 3
    let premises := warmPremises env 4 (if complete then held.appArg! else held) ++ (← premises?)
    let runtime ← runtime?
    if overArrays runtime then
      let nested := (runtime.find? (·.isConstOf `CertiLean.EndToEnd.nestedRouteBase)).isSome
      let externs := hasExternBase runtime
      let scope := if nested then routeClosuresScope externs else routeScope externs
      let (reached, reachedScope) := if complete then
          (ReachedMemories.complete #[routeTiePremise], completeReachedScopeUnder)
        else (ReachedMemories.static #[routeTiePremise], staticReachedScopeUnder)
      return ⟨premises, scope ++ reachedScope reached.others, some reached⟩
    guard !complete
    return ⟨premises, (← contractReachedScope? runtime) ++ staticReachedScope, some .static⟩
  -- The premises on the arguments, the runtime scope and the reached memories of a claim
  -- `EndToEnd.CountedReachedRuns` with the arguments `arguments`, for its form at the reached
  -- memories and, at an entry with scalar parameters, from the initial memory
  -- (`EndToEnd.CountedReachedInitialRuns`, whose arguments are the same).
  let reachedRuns (arguments : Array Expr) : Option (Array String × String × ReachedMemories) :=
    let premises? : Option (Array String) := match arguments[8]?.map (·.consumeMData) with
      | some (Expr.lam _ _ (Expr.lam _ _ fixed _) _) =>
          let fixed := fixed.consumeMData
          match fixed.getAppFn.constName? with
          | some `True => some #[]
          -- the shaped counted claims at reached memories (`CountedShapedCallRefines.reachedRuns`
          -- and the typed and table-typed forms): their premise on the arguments at the entry
          | some `CertiLean.Simulation.Concrete.Heap.ParametersShaped =>
              if fixed.getAppArgs[0]?.any (emptyContext env ``Option.none) then some #[]
              else some #["ParametersShaped entry"]
          | some `CertiLean.Simulation.Concrete.Heap.ParametersRepresent => some represent
          | some `CertiLean.Simulation.Concrete.Heap.ParametersOfTypes => some ofTypes
          -- the claim under the stated assumption (`Tactic.Certify.Assumed.add?`), which
          -- `assumptions` lists
          | some `CertiLean.Simulation.Concrete.Heap.ArgumentsRepresent => some #[]
          | _ => none
      | some pre =>
          match pre.getAppFn.constName? with
          | some `CertiLean.CompCert.V318.Concrete.Runtime.countedBigArguments => some #[big]
          | some `CertiLean.CompCert.V318.Concrete.Runtime.countedBigArgumentsAt => some #[marked]
          | some `CertiLean.CompCert.V318.Concrete.Runtime.deepSetsArguments => some #[deep]
          | some `CertiLean.Runtime.SourceReps => some #["SourceReps caller arguments"]
          | _ => none
      | none => none
    premises?.bind fun premises => arguments[1]?.bind fun runtime =>
      let read := overArrays runtime
      -- the claims of the array route at reached memories (`ArrayCallRefines.reachedRuns`, its
      -- counted, module and runtime forms): a source model with the steps of the `Array`
      -- calls at a runtime map of no contract-array runtime; their pushes write in place, and
      -- at any other memory the counts and the ties of the array route are the premises
      let released? := arguments[3]?.bind fun primitives =>
        (primitives.find? (·.isAppOfArity `CertiLean.EndToEnd.releasedPrimitives 1)).map
          (releasedPremises ·.appArg!)
      let arrayCalls := arguments[3]?.any fun primitives =>
        (primitives.find? (·.isConstOf `CertiLean.Runtime.Primitives.withArrayCalls)).isSome
      let array := !read && arrayCalls
      -- the claims of the counted route (`CountedReachedRuns.of_route`): those contracts and a
      -- source model without the steps of the `Array` calls
      let route := read && !arrayCalls && released?.isNone
      let scope := match runtime.consumeMData with
        | .lam _ _ (.lam _ _ fixed _) _ =>
            if route then some (routeScope (hasExternBase runtime))
            else if fixed.hasLooseBVar 0 || fixed.hasLooseBVar 1 then contractReachedScope? runtime
            else if fixed.consumeMData.isAppOf `CertiLean.EndToEnd.arrayRuntime then
              some "EndToEnd.dispatcher with the assumed Array, String and Thunk contracts"
            else some (runtimeText (fixed.lowerLooseBVars 2 2))
        | _ => contractReachedScope? runtime
      let scope := if array then scope.map (· ++ ", at in-place pushes only") else scope
      let scope := if released?.isSome then scope.map (· ++ releasedReachedScope) else scope
      let reached := ReachedMemories.counted
        (if let some released := released? then released
          else if route then #[routeTiePremise]
          else if read then #[readPremise] else if array then gatedArrayPremises else #[])
      scope.map fun scope => (premises, scope, reached)
  let initialForm (claim : Expr) (premises : Array String) : Option ClaimForm :=
    let initial := ", from the initial memory and the empty source heap"
    match claim.consumeMData.getAppFn.constName? with
    | some `CertiLean.EndToEnd.EntryCountedInitialRuns => some ⟨premises, dispatcher ++ initial,
        none⟩
    | some `CertiLean.EndToEnd.CountedReachedInitialRuns =>
        (reachedRuns claim.consumeMData.getAppArgs).map fun (pre, scope, _) =>
          ⟨premises ++ pre, scope ++ initial, none⟩
    | some `CertiLean.EndToEnd.ModuleEntryCountedInitialRunsWith =>
        claim.consumeMData.getAppArgs[1]?.map fun runtime =>
          ⟨premises, runtimeText runtime ++ initial, none⟩
    | some `CertiLean.EndToEnd.CountedDropsModuleInitialRuns =>
        some ⟨premises, contract ++ initial, none⟩
    | some `CertiLean.EndToEnd.HeaderCountedDropsModuleInitialRuns =>
        some ⟨premises, "generated-main data runtime with the assumed big-number contracts" ++
          initial, none⟩
    | some `CertiLean.EndToEnd.CountedDropsNatArithModuleInitialRuns =>
        some ⟨premises, natArithScope ++ initial, none⟩
    | some `CertiLean.EndToEnd.HeaderCountedDropsNatArithModuleInitialRuns =>
        some ⟨premises, headerNatArithScope ++ initial, none⟩
    | some `CertiLean.EndToEnd.CountedDropsNatCallModuleInitialRuns =>
        some ⟨premises, natArithCallScope ++ initial, none⟩
    | some `CertiLean.EndToEnd.CountedDropsNatIntArithModuleInitialRuns =>
        some ⟨premises, natIntArithScope ++ initial, none⟩
    | some `CertiLean.EndToEnd.CountedDropsNatCallIntArithModuleInitialRuns =>
        some ⟨premises, natCallIntArithScope ++ initial, none⟩
    | _ => none
  -- A counted claim from the initial memory with the source heap of the statics of the table
  -- `table` (`EntryCountedStaticInitialRuns`, `ModuleEntryCountedStaticInitialRunsWith`): at a
  -- table with no entries it is the claim from the empty source heap
  -- (`entryCountedStaticInitialRuns_nil`), with its premise; otherwise every object argument is
  -- the address of a static of the table.
  let staticForm (table : Option Expr) (scope : String) : Option ClaimForm :=
    table.map fun table =>
      if emptyList env table then
        ⟨#["empty source heap at the entry"],
          scope ++ ", from the initial memory and the empty source heap", none⟩
      else
        ⟨#["source heap = the statics of the table at the entry"],
          scope ++ ", from the initial memory and the source heap of the statics of the table",
              none⟩
  match body.getAppFn.constName? with
  | none => none
  | some name =>
  if let some (premises, scope) := tableClaim? env name arguments byteArrayCallScope then
    some ⟨premises, scope, none⟩ else
  match name with
  -- The contract on the source primitives (the last argument) has a proved instance in the
  -- module that defines it: the fragment contracts at `literalPrimitives`
  -- (`Fragment.contract_literalPrimitives`), the byte laws `ByteTagSound` at the primitives of
  -- the source model (`Source.Model.prims_byteTagSound`).
  | `CertiLean.EndToEnd.Refines => some ⟨#[], "every runtime interface", none⟩
  | `CertiLean.EndToEnd.ObjectRefines =>
      some ⟨#[], "IsScalarRuntimeLayer.extend without lean_is_scalar", none⟩
  | `CertiLean.EndToEnd.CallRefines | `CertiLean.EndToEnd.ModuleCallRefines =>
      some ⟨#[], dispatcher, none⟩
  | `CertiLean.EndToEnd.ModuleCallRefinesAt | `CertiLean.Runtime.Header.Inline.Computes =>
      atArg 1 #[]
  | `CertiLean.EndToEnd.EntryCountedRefines | `CertiLean.EndToEnd.ModuleEntryCountedRefines =>
      some ⟨counts, dispatcher, none⟩
  | `CertiLean.EndToEnd.ModuleEntryCountedRefinesAt
  | `CertiLean.EndToEnd.ModuleEntryCountedRefinesWith => atArg 1 counts
  | `CertiLean.EndToEnd.CountedReachedRuns =>
      (reachedRuns arguments).map fun (premises, scope, reached) =>
        ⟨premises, scope ++ countedReachedScopeUnder reached.others, some reached⟩
  | `CertiLean.EndToEnd.CountedStaticReachedRuns =>
      staticReachedRuns (arguments[9]?.bind prePremises?) arguments[5]? arguments[1]?
  | `CertiLean.EndToEnd.CountedStaticReachedRunsAt =>
      staticReachedRuns (some #[]) arguments[6]? arguments[2]?
  | `CertiLean.EndToEnd.FreshCellRuns =>
      (arguments[1]?.bind contractReachedScope?).map fun scope =>
        ⟨#[], scope ++ cellsReachedScope ++
          ", for all fresh constructor forests of the declared arity (FreshImage)", none⟩
  | `CertiLean.EndToEnd.CountedClosedCellRuns =>
      match arguments.back?.bind prePremises?, arguments[1]? with
      | some premises, some runtime =>
          let scope? := if overArrays runtime then some (routeScope (hasExternBase runtime))
            else contractReachedScope? runtime
          scope?.map fun scope => ⟨premises, scope ++ cellsReachedScope, none⟩
      | _, _ => none
  | `CertiLean.EndToEnd.CountedFilledCellRuns | `CertiLean.EndToEnd.FilledCellRuns => do
      let _ ← initializerCells? env arguments
      let (premises, scope, scalars) ← afterCellsForm? env name arguments
      return ⟨premises, scope ++ filledCellsScope scalars, none⟩
  | `CertiLean.EndToEnd.StaticModuleRunsAt => do
      let base ← arguments[2]?
      let over (name : Name) : Bool := (base.find? (·.isConstOf name)).isSome
      let externs := hasExternBase base
      let scope ← if over `CertiLean.EndToEnd.nestedRouteBase then some (routeClosuresScope externs)
        else if over `CertiLean.EndToEnd.routeBase then some (routeScope externs) else none
      return ⟨#[], scope ++ staticObjectsScope, none⟩
  | `CertiLean.EndToEnd.CountedEvaluatedCellRuns | `CertiLean.EndToEnd.EvaluatedCellRuns => do
      let _ ← initializerCells? env arguments
      let (premises, scope, scalars) ← afterCellsForm? env name arguments
      return ⟨premises, scope ++ evaluatedCellsScope scalars, none⟩
  | `CertiLean.EndToEnd.CountedNestedCellRuns =>
      match arguments.back?.bind prePremises?, arguments[1]?, arguments[2]? with
      | some premises, some runtime, some initRuntime => do
          let scope ← contractReachedScope? runtime
          let initializers ← initializersScope? initRuntime
          return ⟨premises, scope ++ cellsReachedScope ++ initializers, none⟩
      | _, _, _ => none
  | `CertiLean.EndToEnd.EntryCountedInitialRuns
  | `CertiLean.EndToEnd.ModuleEntryCountedInitialRunsWith =>
      initialForm body #["empty source heap at the entry"]
  | `CertiLean.EndToEnd.ScalarEntry => arguments[1]?.bind (initialForm · #[])
  | `CertiLean.EndToEnd.EntryCountedStaticInitialRuns => staticForm arguments[5]? dispatcher
  | `CertiLean.EndToEnd.ModuleEntryCountedStaticInitialRunsWith =>
      arguments[1]?.bind fun runtime => staticForm arguments[9]? (runtimeText runtime)
  | `CertiLean.CompCert.V318.Concrete.Runtime.ShapedCallRefines
  | `CertiLean.CompCert.V318.Concrete.Runtime.ShapedModuleCallRefines => atArg 1 shaped
  | `CertiLean.CompCert.V318.Concrete.Runtime.TypedModuleCallRefines => atArg 1 represent
  | `CertiLean.CompCert.V318.Concrete.Runtime.CountedTypedCallRefines
  | `CertiLean.CompCert.V318.Concrete.Runtime.CountedTypedModuleCallRefines =>
      atArg 1 (represent ++ counts)
  | `CertiLean.CompCert.V318.Concrete.Runtime.TableTypedModuleCallRefines => atArg 1 ofTypes
  | `CertiLean.CompCert.V318.Concrete.Runtime.ArgumentsModuleCallRefines => atArg 1 #[]
  | `CertiLean.CompCert.V318.Concrete.Runtime.CountedTableTypedCallRefines
  | `CertiLean.CompCert.V318.Concrete.Runtime.CountedTableTypedModuleCallRefines =>
      atArg 1 (ofTypes ++ counts)
  | `CertiLean.CompCert.V318.Concrete.Runtime.FieldTypedCallRefines =>
      atArg 1 (represent ++ claimed)
  | `CertiLean.CompCert.V318.Concrete.Runtime.ScalarTypedCallRefinesWith =>
      atArg 1 (represent ++ claimed ++ #["ScalarHeapReady caller"] ++ countedAt6)
  | `CertiLean.CompCert.V318.Concrete.Runtime.FieldShapedCallRefines =>
      atArg 1 (shaped ++ claimed)
  | `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedCallRefines
  | `CertiLean.CompCert.V318.Concrete.Runtime.CountedShapedModuleCallRefines =>
      atArg 1 (shaped ++ counts)
  | `CertiLean.CompCert.V318.Concrete.Runtime.CountedScalarShapedCallRefines
  | `CertiLean.CompCert.V318.Concrete.Runtime.CountedScalarShapedModuleCallRefines =>
      atArg 1 (shaped ++ counts ++ #["ScalarHeapReady caller"])
  | `CertiLean.CompCert.V318.Concrete.Runtime.CountedScalarShapedStaticReachedAt =>
      arguments[1]?.map fun runtime =>
        ⟨shaped ++ #["ScalarHeapReady caller"], runtimeText runtime ++ staticReachedScope,
          some .static⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedCallRefines =>
      atArg 1 (shaped ++ claimed ++ #["ScalarHeapReady caller"])
  | `CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedCallRefinesWith =>
      atArg 1 (shaped ++ claimed ++ #["ScalarHeapReady caller"] ++ countedAt6)
  | `CertiLean.CompCert.V318.Concrete.Runtime.ArgumentsCountedRefines =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry", "CountsReady entry"],
        s!"{runtimeText runtime} from callers whose arguments are ArgumentsReady and whose memory \
          is CountsReady at the headroom: saturated objects and single-threaded constructors \
          only, one thread", none⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.TaggedArgumentsCountedRefines =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry", "ConstructorsTagged entry",
          "ObjectTagDiscriminant arguments", "CountsReady entry"],
        s!"{runtimeText runtime} from callers whose arguments are ArgumentsReady constructor \
          values in a ConstructorsTagged entry frame and whose memory is CountsReady at the \
          headroom: saturated objects and single-threaded constructors only, one thread", none⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.StaticsCountedRefines =>
      atArg 1 (tables ++ #["CountedArgumentsReady entry", "Persistent statics entry",
        "CountsReady entry"])
  | `CertiLean.CompCert.V318.Concrete.Runtime.TaggedStaticsCountedRefines =>
      atArg 1 (tables ++ #["CountedArgumentsReady entry", "ConstructorsTagged entry",
        "ObjectTagDiscriminant arguments", "Persistent statics entry", "CountsReady entry"])
  | `CertiLean.CompCert.V318.Concrete.Runtime.StaticsCountedStaticReachedAt =>
      arguments[1]?.map fun runtime =>
        ⟨tables ++ #["CountedArgumentsReady entry", "Persistent statics entry"],
          runtimeText runtime ++ staticReachedScope, some .static⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.TaggedStaticsCountedStaticReachedAt =>
      arguments[1]?.map fun runtime =>
        ⟨tables ++ #["CountedArgumentsReady entry", "ConstructorsTagged entry",
            "ObjectTagDiscriminant arguments", "Persistent statics entry"],
          runtimeText runtime ++ staticReachedScope, some .static⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.ArgumentsCountedStaticReachedAt =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry"],
        s!"{runtimeText runtime} from callers whose arguments are ArgumentsReady: saturated \
          objects and single-threaded constructors only, one thread" ++ staticReachedScope,
        some .static⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.TaggedArgumentsCountedStaticReachedAt =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry", "ConstructorsTagged entry",
          "ObjectTagDiscriminant arguments"],
        s!"{runtimeText runtime} from callers whose arguments are ArgumentsReady constructor \
          values in a ConstructorsTagged entry frame: saturated objects and single-threaded \
          constructors only, one thread" ++ staticReachedScope, some .static⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureCountedRefinesWith =>
      atArg 1 #["CountsReady entry", "EmbeddedClosureHeapRelation caller"]
  | `CertiLean.EndToEnd.ModuleEntryClosureOwnedRefines =>
      atArg 1 #["ArgumentsReady entry", "CountsFit entry", "CountsReady entry",
        "EmbeddedClosureHeapRelation caller"]
  | `CertiLean.EndToEnd.ModuleEntryClosureSpinesRefines
  | `CertiLean.EndToEnd.ModuleEntryClosureSpinesRefinesTo =>
      atArg 1 #["ArgumentsReady entry", "CountsFit entry", "ParametersSpines entry",
        "CountsReady entry", "EmbeddedClosureHeapRelation caller"]
  | `CertiLean.EndToEnd.ModuleEntryClosureContractsRefines =>
      atArg 1 #["ArgumentsReady entry", "CountsFit entry", "ParametersSpines entry",
        "CountsReady entry", "EmbeddedClosureHeapRelation caller", "MpzTied caller"]
  | `CertiLean.EndToEnd.ModuleEntryClosureContractsReachedRefines =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry", "ParametersSpines entry"],
        runtimeText runtime ++ closureContractsReachedScope,
        some (.closure #["CountsFit entry", "MpzTied caller"])⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureContractsLayoutRefines =>
      arguments[1]?.map fun runtime =>
        if arguments[12]?.any (emptyList env) then
          ⟨#[], runtimeText runtime ++ closureContractsLayoutScope,
            some (.layout #["MpzTied caller"])⟩
        else
          ⟨#["ParametersSpines entry"], runtimeText runtime ++ closureContractsSpinesLayoutScope,
            some (.layout #["MpzTied caller"])⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureOwnedInitialRefines =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry", "CountsFit entry",
          "CountsReady entry", "EmbeddedClosureHeapRelation caller"],
        runtimeText runtime ++ closureInitialScope, none⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureSpinesInitialRefines =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry", "CountsFit entry",
          "ParametersSpines entry", "CountsReady entry", "EmbeddedClosureHeapRelation caller"],
        runtimeText runtime ++ closureInitialScope, none⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureCountedInitialRefines =>
      arguments[1]?.map fun runtime =>
        ⟨#["CountsReady entry", "EmbeddedClosureHeapRelation caller"],
          runtimeText runtime ++ closureInitialScope, none⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureOwnedReachedRefines =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry"],
        runtimeText runtime ++ closureReachedFitScope, some (.closure #["CountsFit entry"])⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureSpinesReachedRefines =>
      arguments[1]?.map fun runtime => ⟨#["ArgumentsReady entry", "ParametersSpines entry"],
        runtimeText runtime ++ closureReachedFitScope, some (.closure #["CountsFit entry"])⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureOwnedUnkeptRefines =>
      arguments[1]?.map fun runtime => ⟨#[], runtimeText runtime ++ closureUnkeptScope,
        some (.closure #["ArgumentsReady entry", "CountsFit entry"])⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureSpinesUnkeptRefines =>
      arguments[1]?.map fun runtime => ⟨#["ParametersSpines entry"],
        runtimeText runtime ++ closureUnkeptScope,
        some (.closure #["ArgumentsReady entry", "CountsFit entry"])⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureOwnedRootsRefines =>
      arguments[1]?.map fun runtime => ⟨#[], runtimeText runtime ++ closureRootsScope, some .layout⟩
  | `CertiLean.EndToEnd.ClosureWrapperRootsRefines =>
      arguments[2]?.map fun runtime => ⟨#["ParametersSpines on forwarded arguments"],
        runtimeText runtime ++ wrapperRootsScope, none⟩
  | `CertiLean.EndToEnd.ClosureWrapperRootsUnder => do
      let premises ← forwardedPremises? (← arguments[12]?)
      arguments[2]?.map fun runtime => ⟨premises, runtimeText runtime ++ wrapperRootsScope, none⟩
  | `CertiLean.EndToEnd.AccumulatorWrapperRootsRefines =>
      arguments[2]?.map fun runtime => ⟨#["ParametersSpines on forwarded arguments"],
        runtimeText runtime ++ accumulatorRootsScope, none⟩
  | `CertiLean.EndToEnd.AccumulatorWrapperRootsUnder => do
      let premises ← forwardedPremises? (← arguments[11]?)
      arguments[2]?.map fun runtime => ⟨premises, runtimeText runtime ++ accumulatorRootsScope,
        none⟩
  | `CertiLean.EndToEnd.AccumulatorWrapperRefines =>
      arguments[2]?.map fun runtime => ⟨#["ArgumentsReady on forwarded and retained values",
        "CountsFit at the room of the loop claim", "ParametersSpines on forwarded arguments"],
        runtimeText runtime ++ " The loop returns an owned constructor. The caller may inspect " ++
          "its tag and retain a field under the joint ownership and count conditions.", none⟩
  | `CertiLean.EndToEnd.ScalarWrapperRefines =>
      arguments[2]?.map fun runtime => ⟨#["ClosureEntryPre on forwarded arguments"],
        runtimeText runtime ++ " The wrapper initializes scalar constructors and forwards " ++
          "to a helper under its closure, ownership, spine and reference count conditions.", none⟩
  | `CertiLean.EndToEnd.ClosureWrapperRefines =>
      arguments[1]?.map fun runtime => ⟨#["ClosureEntryPre on forwarded arguments"],
        runtimeText runtime ++ " The wrapper forwards to a helper under its closure, " ++
          "ownership, spine and reference count conditions.", none⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureSpinesRootsRefines =>
      arguments[1]?.map fun runtime => ⟨#["ParametersSpines entry"],
        runtimeText runtime ++ closureSpinesRootsScope, some .layout⟩
  | `CertiLean.EndToEnd.ModuleEntryClosureCountedReachedRefines =>
      arguments[1]?.map fun runtime => ⟨#[], runtimeText runtime ++ closureReachedScope,
        some .closure⟩
  | `CertiLean.EndToEnd.GroundCallRefines => some ⟨#["GroundStatics.Placed caller"], dispatcher,
      none⟩
  | `CertiLean.EndToEnd.StaticCallRefines => some ⟨#["StaticValues.Placed caller"], dispatcher,
      none⟩
  | `CertiLean.EndToEnd.StaticCallRefinesAt =>
      some ⟨#["StaticValues.PlacedAt caller"], dispatcher, none⟩
  | `CertiLean.EndToEnd.Closing.Replicated.DirectRuns =>
      some ⟨#[], s!"EndToEnd.arrayRuntime for the array initializer and {dispatcher} for the \
        reader, from program entry with the array marking walk and release, excluding lock acquisition",
        none⟩
  | `CertiLean.EndToEnd.Closing.Replicated.RecordRuns =>
      some ⟨#[], s!"EndToEnd.arrayRuntime for the array initializer and {dispatcher} for the \
        record initializer and reader, from program entry with both marking walks and releases, \
        excluding lock acquisition", none⟩
  | `CertiLean.EndToEnd.Closing.Replicated.Runs =>
      some ⟨#[], s!"EndToEnd.arrayRuntime for the array initializer and {dispatcher} for the \
        record initializer, forwarding initializer and reader, from program entry with all \
        three marking walks and releases, excluding lock acquisition", none⟩
  | `CertiLean.EndToEnd.Closing.Pack.ChainReturns =>
      some ⟨#[], s!"{dispatcher} with the array runtimes for array stages, from initial \
        memory through publication stores to the warm getter, excluding lock acquisition", none⟩
  | `CertiLean.EndToEnd.Closing.Pack.ReadReturns =>
      some ⟨#[], s!"{dispatcher} with the array runtimes for array stages, from initial \
        memory through publication stores and the module initializer's assignments to the \
        constant, excluding lock acquisition", none⟩
  | `CertiLean.EndToEnd.Closing.TaggedPublication.Runs =>
      some ⟨#[], s!"{dispatcher}, warm reader after the tagged literal and forwarding \
        initializers run from program entry and publish both cells, excluding lock acquisition",
        none⟩
  | `CertiLean.EndToEnd.Closing.StaticPublication =>
      some ⟨#[], s!"{dispatcher}, warm reader after the initializer returns an opaque static \
        pointer from program entry and the cell is published, excluding lock acquisition", none⟩
  | `CertiLean.EndToEnd.OnceCallRefines => some ⟨warm, dispatcher, none⟩
  | `CertiLean.EndToEnd.OnceNestedCellRuns =>
      (arguments[2]?.bind initializersScope?).map fun initializers =>
        ⟨#[], s!"{dispatcher}, from the initial memory with each once cell holding the value its \
          initializer computes from the cells it reads{initializers}", none⟩
  | `CertiLean.EndToEnd.OnceInitialRefines =>
      if type.consumeMData.isForall then none
      else some ⟨#[], "EndToEnd.onceColdDispatcher, from the initial memory of the program", none⟩
  | `CertiLean.EndToEnd.OnceInitialRefinesAt =>
      if type.consumeMData.isForall then none
      else some ⟨#[], "EndToEnd.onceColdDispatcherAt, from the initial memory of the program", none⟩
  | `CertiLean.EndToEnd.OnceObjectInitialRefines =>
      if type.consumeMData.isForall then none
      else some ⟨#[], "EndToEnd.onceColdDispatcher, from the initial memory of the program", none⟩
  | `CertiLean.EndToEnd.OnceObjectNestedRefines => do
      let argument ← arguments[1]?
      let depth ← argument.rawNatLit? <|> argument.nat?.filter (fun numeral => argument == mkNatLit numeral)
      closed 9 #["stored values at the declared once cells are objects of their IR types"]
        s!"EndToEnd.onceColdDispatcherAt at depth {depth}, \
          from the initial memory with empty source cells; refinement of terminating source runs \
          at matching cold or warm cells"
  | `CertiLean.EndToEnd.OnceObjectScalarRefines => do
      let argument ← arguments[1]?
      let depth ← argument.rawNatLit? <|> argument.nat?.filter (fun numeral => argument == mkNatLit numeral)
      closed 10 #["stored values at the declared object once cells are objects of their IR types"]
        s!"EndToEnd.onceColdDispatcherAt at depth {depth}, \
          from the initial memory with empty source cells and the fixed stored values of the claim \
          at its scalar once cells; refinement of terminating source runs at matching cold or warm \
          cells"
  | `CertiLean.EndToEnd.OnceCellsCallRefinesWarm =>
      arguments[0]?.map fun premise => ⟨warmPremises env 4 premise ++
          #["typed: GeneratedValueType (value c) τ", "stored: IsObject (value c)",
            "tagged: each static read holds a tagged scalar"],
        "EndToEnd.onceColdDispatcher, with the once cell read cold or warm", none⟩
  | `CertiLean.EndToEnd.WarmCallRefines =>
      arguments[2]?.map fun premise => ⟨warmPremises env 4 premise, dispatcher, none⟩
  | `CertiLean.EndToEnd.WarmCountedRefines =>
      arguments[2]?.map fun premise => ⟨warmPremises env 4 premise ++ counts, dispatcher, none⟩
  | `CertiLean.EndToEnd.WarmCountedRefinesAt =>
      match arguments[4]?, arguments[1]? with
      | some premise, some runtime =>
          some ⟨warmPremises env 4 premise ++ counts, runtimeText runtime, none⟩
      | _, _ => none
  | `CertiLean.EndToEnd.WarmCountedStaticReachedAt =>
      match arguments[4]?, arguments[1]? with
      | some premise, some runtime =>
          some ⟨warmPremises env 4 premise, runtimeText runtime ++ staticReachedScope,
            some .static⟩
      | _, _ => none
  | `CertiLean.EndToEnd.Closing.WarmModuleCallRefinesAt =>
      match arguments[0]?, arguments[2]? with
      | some premise, some runtime => some ⟨warmPremises env 4 premise, runtimeText runtime, none⟩
      | _, _ => none
  | `CertiLean.EndToEnd.Closing.WarmModuleCountedRefinesAt =>
      match arguments[0]?, arguments[2]? with
      | some premise, some runtime =>
          some ⟨warmPremises env 4 premise ++ counts, runtimeText runtime, none⟩
      | _, _ => none
  | `CertiLean.EndToEnd.Closing.WarmModuleCountedStaticReachedAt =>
      match arguments[0]?, arguments[2]? with
      | some premise, some runtime =>
          some ⟨warmPremises env 4 premise, runtimeText runtime ++ staticReachedScope,
            some .static⟩
      | _, _ => none
  | `CertiLean.EndToEnd.Closing.WarmModuleCountedInitialRuns =>
      arguments[1]?.map fun runtime =>
        ⟨#[], s!"{runtimeText runtime}, from the initial memory and source heap of checked \
          closure statics with only boxed scalar captures", none⟩
  | `CertiLean.EndToEnd.Closing.WarmModuleValueInitialRuns =>
      arguments[1]?.map fun runtime =>
        ⟨#[], s!"{runtimeText runtime}, from the initial memory and the initial source state", none⟩
  | `CertiLean.EndToEnd.Closing.WarmModuleClosedCellRuns =>
      arguments[1]?.map fun runtime =>
        ⟨#[], s!"{runtimeText runtime}, from the initial memory and the initial source state with \
          each once cell holding the value its initializer returns", none⟩
  | `CertiLean.EndToEnd.GroundInitialRefines | `CertiLean.EndToEnd.GroundStringInitialRefines
  | `CertiLean.EndToEnd.GroundStringInitialRuns
  | `CertiLean.EndToEnd.GroundConstructorInitialRefines
  | `CertiLean.EndToEnd.GroundConstructorInitialRuns
  | `CertiLean.EndToEnd.GroundValueConstructorInitialRuns =>
      some ⟨#[], "EndToEnd.dispatcher at the initial memory", none⟩
  | `CertiLean.EndToEnd.ContractCallRefines | `CertiLean.EndToEnd.ContractModuleCallRefines =>
      some ⟨#[], contract, none⟩
  | `CertiLean.EndToEnd.ContractOnceCallRefines
  | `CertiLean.EndToEnd.ContractOnceModuleCallRefines => some ⟨warm, contract, none⟩
  | `CertiLean.EndToEnd.ContractTablesModuleCallRefines =>
    some ⟨listTables, contract, none⟩
  | `CertiLean.EndToEnd.ContractTablesValueInitialRuns =>
    some ⟨#[], s!"{contract}, from the initial memory and the initial source state", none⟩
  | `CertiLean.EndToEnd.ContractOnceClosedCellRuns
  | `CertiLean.EndToEnd.ContractOnceClosedCellRunsAt =>
    arguments[0]?.map fun base =>
      let isDispatcher (expr : Expr) :=
        expr.consumeMData.getAppFn.isConstOf ``CertiLean.EndToEnd.dispatcher
      let scope := match base.consumeMData with
        | .lam _ _ inner _ => if isDispatcher inner then contract else runtimeText inner
        | other =>
          if other.getAppFn.isConstOf `CertiLean.Tactic.Header.IntArithRun.extend &&
              other.getAppArgs[0]?.any isDispatcher then intArithScope
          else runtimeText other
      let atClaim := body.isAppOf ``CertiLean.EndToEnd.ContractOnceClosedCellRunsAt
      ⟨#[], s!"{scope}, from the initial memory and the initial source state with each once cell \
        holding the value its initializer returns\
        {if atClaim then " at the runtime interfaces of the claim" else ""}", none⟩
  | `CertiLean.EndToEnd.CountedContractCallRefines
  | `CertiLean.EndToEnd.CountedContractModuleCallRefines => some ⟨counts, contract, none⟩
  | `CertiLean.EndToEnd.CountedDropsModuleCallRefines => some ⟨counts.push big, contract, none⟩
  | `CertiLean.EndToEnd.CountedDropsTablesModuleCallRefines =>
    some ⟨listTables ++ counts.push big, contract, none⟩
  | `CertiLean.EndToEnd.CountedMarkedTablesModuleCallRefines =>
    some ⟨listTables ++ counts.push marked, contract, none⟩
  | `CertiLean.EndToEnd.DeepSetsModuleCallRefines =>
      some ⟨counts.push deep, contract, none⟩
  | `CertiLean.EndToEnd.ContractCallRefinesTied
  | `CertiLean.EndToEnd.ContractModuleCallRefinesTied =>
      arguments[1]?.map fun runtime => ⟨#[],
        if runtime.consumeMData.getAppFn.isConstOf ``CertiLean.EndToEnd.dispatcher then contract
        else s!"statement {name} at {runtimeText runtime}", none⟩
  | `CertiLean.EndToEnd.HeaderContractCallRefines
  | `CertiLean.EndToEnd.HeaderContractModuleCallRefines =>
      some ⟨#[], "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.HeaderCountedContractModuleCallRefines =>
      some ⟨counts, "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.HeaderCountedDropsModuleCallRefines =>
      some ⟨counts.push big, "generated-main data runtime with the assumed big-number contracts",
          none⟩
  | `CertiLean.EndToEnd.HeaderDeepSetsModuleCallRefines =>
      some ⟨counts.push deep,
        "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.HeaderContractOnceCallRefines
  | `CertiLean.EndToEnd.HeaderContractOnceModuleCallRefines =>
      some ⟨warm, "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.HeaderContractOnceShapedModuleCallRefines =>
      some ⟨shapedAt 2 ++ #["CountsReady caller", "MpzTied caller"] ++ warmAt 1,
        "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.CoveredContractCallRefines =>
      some ⟨#["CoveredFact entry", "CountsReady caller", "1 + (headroom + budget) < 2 ^ 31",
          "MpzTied caller"],
        "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.HeaderContractShapedCallRefines =>
      some ⟨shapedAt 1 ++ #["CountsReady caller", "MpzTied caller"],
        "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.HeaderContractScalarShapedCallRefines =>
      some ⟨shapedAt 1 ++ #["CountsReady caller", "MpzTied caller", "ScalarHeapReady caller"],
        "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.HeaderContractMemberCallRefines =>
      some ⟨shapedAt 1 ++
          (if binderTypeIs env head 2 `CertiLean.Simulation.Concrete.Heap.ClaimContext &&
              arguments[2]?.any (emptyContext env ``List.nil) then #[]
            else #["ParametersClaimed entry"]) ++
          #["CountsReady caller", "MpzTied caller", "ScalarHeapReady caller"],
        "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.HeaderContractWarmShapedCallRefines =>
      some ⟨shapedAt 2 ++ #["CountsReady caller", "MpzTied caller"] ++
          (if arguments[4]?.any (emptyList env) then #[] else #["StaticValues.PlacedAt caller"]) ++
          (if arguments[5]?.any (emptyList env) then #[] else warm),
        "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.HeaderWarmShapedStaticInitialRuns =>
      some ⟨shapedAt 5, "generated-main data runtime with the assumed big-number contracts, from \
        the initial memory of the program", none⟩
  | `CertiLean.EndToEnd.HeaderContractTypedCallRefines =>
      some ⟨ofTypes ++ #["CountsReady caller", "MpzTied caller"],
        "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.NatArithCallRefines => some ⟨#[], natArithScope, none⟩
  | `CertiLean.EndToEnd.NatArithModuleCallRefines =>
      closed 5 #[] (natArithScope ++ ", at the MPZ ghost tied to the entry world and heap")
  | `CertiLean.EndToEnd.NatArithOnceModuleCallRefines => some ⟨warm, natArithScope, none⟩
  | `CertiLean.EndToEnd.CountedNatArithCallRefines
  | `CertiLean.EndToEnd.CountedNatArithModuleCallRefines => some ⟨counts, natArithScope, none⟩
  | `CertiLean.EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines =>
      some ⟨counts.push big, natArithScope, none⟩
  | `CertiLean.EndToEnd.CountedDropsNatArithTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push big, natArithScope, none⟩
  | `CertiLean.EndToEnd.Closing.Input.CountedDropsNatAbsCallRefines =>
      some ⟨counts.push big, natAbsCallScope, none⟩
  | `CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines =>
      some ⟨counts.push big, natArithCallScope, none⟩
  | `CertiLean.EndToEnd.DeepSetsNatArithModuleCallRefines =>
      some ⟨counts.push deep, natArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderNatArithCallRefines => some ⟨#[], headerNatArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderNatArithModuleCallRefines =>
      closed 5 #[] (headerNatArithScope ++ ", at the MPZ ghost tied to the entry world and heap")
  | `CertiLean.EndToEnd.HeaderNatArithOnceModuleCallRefines => some ⟨warm, headerNatArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderNatArithShapedCallRefines =>
      some ⟨shapedAt 1 ++ #["CountsReady caller", "MpzTied caller"], headerNatArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderNatArithScalarShapedCallRefines =>
      some ⟨shapedAt 1 ++ #["CountsReady caller", "MpzTied caller", "ScalarHeapReady caller"],
        headerNatArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderContractShapedModuleCallRefines =>
      some ⟨shapedAt 1 ++ #["CountsReady caller", "MpzTied caller"],
        "generated-main data runtime with the assumed big-number contracts", none⟩
  | `CertiLean.EndToEnd.HeaderNatArithShapedModuleCallRefines =>
      some ⟨shapedAt 1 ++ #["CountsReady caller", "MpzTied caller"], headerNatArithScope, none⟩
  | `CertiLean.EndToEnd.CountedNatArithOnceModuleCallRefines =>
      some ⟨warm ++ counts, natArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderCountedNatArithOnceModuleCallRefines =>
      some ⟨warm ++ counts, headerNatArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderCountedNatArithModuleCallRefines =>
      some ⟨counts, headerNatArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderCountedDropsNatArithModuleCallRefines =>
      some ⟨counts.push big, headerNatArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderCountedDropsNatArithScalarCallRefines =>
      some ⟨(counts.push big).push "ScalarHeapReady caller", headerNatArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderDeepSetsNatArithModuleCallRefines =>
      some ⟨counts.push deep, headerNatArithScope, none⟩
  | `CertiLean.EndToEnd.IntArithCallRefines | `CertiLean.EndToEnd.IntArithModuleCallRefines =>
      some ⟨#[], intArithScope, none⟩
  | `CertiLean.EndToEnd.IntArithOnceCallRefines
  | `CertiLean.EndToEnd.IntArithOnceModuleCallRefines => some ⟨warm, intArithScope, none⟩
  | `CertiLean.EndToEnd.CountedIntArithCallRefines => some ⟨counts, intArithScope, none⟩
  | `CertiLean.EndToEnd.Closing.Input.CountedDropsIntArithModuleCallRefines =>
      some ⟨counts.push big, intArithScope, none⟩
  | `CertiLean.EndToEnd.CountedDropsIntArithTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push big, intArithScope, none⟩
  | `CertiLean.EndToEnd.CountedNatAbsCallRefines => some ⟨counts, natAbsScope, none⟩
  | `CertiLean.EndToEnd.CountedDropsNatAbsTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push big, natAbsScope, none⟩
  | `CertiLean.EndToEnd.CountedDropsNatArithNatAbsTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push big, natArithNatAbsScope, none⟩
  | `CertiLean.EndToEnd.CountedDropsNatIntArithTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push big, natIntArithScope, none⟩
  | `CertiLean.EndToEnd.Closing.Input.CountedDropsNatIntArithModuleCallRefines =>
      some ⟨counts.push big, natIntArithScope, none⟩
  | `CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallIntArithModuleCallRefines =>
      some ⟨counts.push big, natCallIntArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderIntArithCallRefines => some ⟨#[], headerIntArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderIntArithOnceCallRefines => some ⟨warm, headerIntArithScope, none⟩
  | `CertiLean.EndToEnd.IntBuilderCallRefines =>
      arguments[2]?.bind fun base =>
        (contractBaseScope? (mkApp (mkConst `CertiLean.Tactic.Header.IntArithRun.extend) base)).bind
          fun scope => closed 5 (warm ++ counts ++
            #["HeapImage.WellFormed entry", "ImageUnshared entry []"]) scope
  | `CertiLean.EndToEnd.HeaderCountedDropsIntArithTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push big, headerIntArithScope, none⟩
  | `CertiLean.EndToEnd.CountedMarkedNatAbsTables =>
      some ⟨listTables ++ counts.push marked, natAbsScope, none⟩
  | `CertiLean.EndToEnd.CountedMarkedIntArithTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push marked, intArithScope, none⟩
  | `CertiLean.EndToEnd.HeaderCountedMarkedIntArithTablesModuleCallRefines =>
      some ⟨listTables ++ counts.push marked, headerIntArithScope, none⟩
  | `CertiLean.EndToEnd.ArrayCallRefines => some ⟨gatedArrayPremises, gatedArrayScope, none⟩
  | `CertiLean.EndToEnd.NatCallRefines | `CertiLean.EndToEnd.NatModuleCallRefines =>
      some ⟨#[], natCallScope, none⟩
  | `CertiLean.EndToEnd.ByteArrayCallRefines | `CertiLean.EndToEnd.ByteArrayModuleCallRefines =>
      some ⟨#[], byteArrayCallScope, none⟩
  | `CertiLean.EndToEnd.HeaderReadDropCallRefines
  | `CertiLean.EndToEnd.ReadDropCallRefines | `CertiLean.EndToEnd.ReadDropRoomCallRefines =>
      let premises := #["ArgumentsReady entry (released parameters)", "CountsReady caller",
        headersPremise, "ReadTie caller"]
      let premises := if name != `CertiLean.EndToEnd.ReadDropCallRefines then
          premises.push "CountsFit entry (increments before releases)"
        else premises
      let base := if name == `CertiLean.EndToEnd.HeaderReadDropCallRefines then
          "DataRuntime with generated projection helpers"
        else "EndToEnd.dispatcher"
      some ⟨premises, s!"{base} with read-only runtime contracts and owned releases", none⟩
  | `CertiLean.EndToEnd.CountedArrayCallRefines =>
      some ⟨gatedArrayPremises.push "CountsReady caller", gatedArrayScope, none⟩
  | `CertiLean.EndToEnd.ArrayCallRefinesAt =>
      arguments[1]?.map fun runtime =>
        ⟨gatedArrayPremises, s!"{runtimeText runtime}, {gatedTieScope}", none⟩
  | `CertiLean.EndToEnd.ArrayModuleCallRefines => some ⟨gatedArrayPremises, gatedArrayScope, none⟩
  | `CertiLean.EndToEnd.CountedArrayModuleCallRefines =>
      some ⟨gatedArrayPremises.push "CountsReady caller", gatedArrayScope, none⟩
  | `CertiLean.EndToEnd.HeaderArrayCallRefines =>
      closed 4 gatedArrayPremises headerGatedArrayScope
  | `CertiLean.EndToEnd.HeaderArrayModuleCallRefines =>
      closed 5 gatedArrayPremises headerGatedArrayScope
  | `CertiLean.EndToEnd.HeaderCountedArrayCallRefines =>
      closed 4 (gatedArrayPremises.push "CountsReady caller") headerGatedArrayScope
  | `CertiLean.EndToEnd.HeaderCountedArrayModuleCallRefines =>
      closed 5 (gatedArrayPremises.push "CountsReady caller") headerGatedArrayScope
  -- the claims of the array route under the stated assumption (`Tactic.Certify.Assumed.add?`)
  | `CertiLean.EndToEnd.ArgumentsArrayRuns =>
      let runtime := arguments[2]?.map fun runtime => match runtime.consumeMData with
        | .lam _ _ fixed _ => fixed.headBeta.consumeMData.getAppFn.constName?
        | other => other.getAppFn.constName?
      match runtime with
      | some (some `CertiLean.EndToEnd.arrayRuntime) =>
          some ⟨#[], s!"EndToEnd.dispatcher{argumentsArrayScope}", none⟩
      | some (some `CertiLean.EndToEnd.headerArrayRuntime) =>
          some ⟨#[], s!"generated-main data runtime{argumentsArrayScope}", none⟩
      | _ => none
  | `CertiLean.EndToEnd.ArrayModuleCallRefinesAt =>
      arguments[1]?.map fun runtime =>
        ⟨gatedArrayPremises, s!"{runtimeText runtime}, {gatedTieScope}", none⟩
  | `CertiLean.EndToEnd.ArrayContractCallRefines => some ⟨arrayPremises, contractArrayScope, none⟩
  | `CertiLean.EndToEnd.CountedContractArrayModuleCallRefines =>
      some ⟨counts ++ #[marked, readPremise], contractArrayScope, none⟩
  | `CertiLean.EndToEnd.HeaderCountedContractArrayModuleCallRefines =>
      some ⟨counts ++ #[marked, readPremise], headerContractArrayScope, none⟩
  | `CertiLean.EndToEnd.ReleasedModuleCallRefines =>
      arguments[0]?.map (⟨counts ++ releasedPremises ·, contractArrayScope, none⟩)
  | `CertiLean.EndToEnd.HeaderReleasedModuleCallRefines =>
      arguments[0]?.map (⟨counts ++ releasedPremises ·, headerContractArrayScope, none⟩)
  | `CertiLean.EndToEnd.HeaderRouteModuleCallRefines =>
      arguments[0]?.map (⟨counts ++ routePremises ·, routeScope externs, none⟩)
  | `CertiLean.EndToEnd.HeaderRouteTablesModuleCallRefines
  | `CertiLean.EndToEnd.HeaderRouteBuiltModuleCallRefines =>
      arguments[0]?.map (⟨listTables ++ counts ++ routePremises ·, routeScope externs, none⟩)
  | `CertiLean.EndToEnd.HeaderRouteClosuresModuleCallRefines =>
      arguments[0]?.map fun need =>
        ⟨(listTables ++ counts ++ routePremises need).push nestedClosuresPremise,
          routeClosuresScope externs, none⟩
  | `CertiLean.EndToEnd.HeaderArrayContractCallRefines =>
      some ⟨arrayPremises, headerContractArrayScope, none⟩
  | `CertiLean.EndToEnd.ArrayGroundCallRefines =>
      some ⟨arrayPremises.push "GroundStatics.Placed caller", arrayScope, none⟩
  | `CertiLean.EndToEnd.ArrayStaticCallRefines =>
      some ⟨arrayPremises.push "StaticValues.PlacedAt caller", arrayScope, none⟩
  | `CertiLean.EndToEnd.ArrayStaticModuleCallRefines =>
      some ⟨arrayPremises.push "StaticValues.PlacedAt caller", arrayScope, none⟩
  | `CertiLean.EndToEnd.CountedArrayStaticModuleCallRefines =>
      some ⟨(arrayPremises.push "StaticValues.PlacedAt caller").push "CountsReady caller",
        arrayScope, none⟩
  | `CertiLean.EndToEnd.ArrayGroundStringInitialRuns
  | `CertiLean.EndToEnd.ArrayGroundValueInitialRuns =>
      some ⟨#[], s!"{arrayScope}, from the initial memory and the initial source state", none⟩
  | `CertiLean.Source.Claim.TotalCorrect =>
      some ⟨#[], "statement CertiLean.Source.Claim.TotalCorrect", none⟩
  | `CertiLean.EmitC.ToClight.GroundRefines => some ⟨#[], groundRefinesScope, none⟩
  | `CertiLean.EndToEnd.Closing.GroundClaim => some ⟨#[], groundRefinesScope, none⟩
  | `CertiLean.CompCert.V318.Concrete.Runtime.OwnedBigCallRefinesFromAtPrims =>
      let room := ((arguments[0]?.bind (·.consumeMData.nat?)).map toString).getD "headroom"
      arguments[3]?.map fun base =>
        let runtime := match base.consumeMData with
          | .lam _ _ result _ =>
              if result.hasLooseBVars then "every runtime interface" else runtimeText result
          | other => runtimeText other
        ⟨#["OwnedLocalsReady entry", "DropsBig entry", s!"CountsReady {room} caller",
            "MpzTied caller"],
          s!"{runtime} with the assumed big-number contracts", none⟩
  | _ => none

/-- The stated assumptions (`@[certilean_assumption]`, `Assumption.assumptionsIn`) of the
statements of the theorems `claims`, each once, in the order of `claims`: the claims that a verdict
lists and the theorems that its certification added (`addedTheorems`), so that an assumption
of a claim other than the principal one is reported too. A name without a constant has none. -/
def claimAssumptions (env : Environment) (claims : List Name) : Array Name :=
  let types := claims.eraseDups.filterMap fun n => (env.find? n).map (·.type)
  types.foldl (fun found type => (CertiLean.Assumption.assumptionsIn env type).foldl
    (fun found n => if found.contains n then found else found.push n) found) #[]

/-- The names of the theorems that one certification added to the certifying environment, read
off the environments `before` and `after` it: every theorem of `after` that `before` lacks, other
than the constants of the module that it copied (`copied`). Its claims, the facts and the claims of
the nested certificates and initializers that it proves (`NestedCells.certifyCell`) and the
grafted claims of a second decision are among them, whatever the step that added them; for
`claimTheorem` and `claimAssumptions`. -/
def addedTheorems (before after : Environment) (copied : NameSet := {}) : Array Name :=
  after.constants.map₂.foldl (init := #[]) fun added name info =>
    match info with
    | .thmInfo _ => if before.contains name || copied.contains name then added else added.push name
    | _ => added

/-- The named premises among the leading hypotheses of the statement `type`, which the head of its
conclusion does not state: `ApplicationsReturnConstructors` (closure applications return
constructors), `ArgumentClosuresRun` and `RouteForeignClosures` (`foreignClosuresPremise`: the calls
of the closures that the module does not build itself are runs of C functions),
`RouteForeignClosuresAt` at each nesting depth up to a bound (`nestedClosuresPremise`: the same for
the calls of each depth), and `BuiltClosuresRun` (`builtClosuresPremise`: so are those of the
closures that it builds of functions that it does not certify). -/
def namedRunPremises (type : Expr) : Array String := Id.run do
  let mut premises := #[]
  let mut rest := type.consumeMData
  while true do
    let .forallE _ domain body _ := rest | break
    let domain := domain.consumeMData
    -- A branch on the object returned by an application needs a constructor
    -- result. Report the premise only when the checked statement contains it.
    if domain.isAppOf ``CertiLean.CompCert.V318.Concrete.Runtime.ApplicationsReturnConstructors then
      premises := premises.push "ApplicationsReturnConstructors"
    if domain.isAppOf ``CertiLean.EndToEnd.Closing.ArgumentClosuresRun ||
        domain.isAppOf ``CertiLean.EndToEnd.RouteForeignClosures then
      premises := premises.push foreignClosuresPremise
    if domain.getForallBody.consumeMData.isAppOf ``CertiLean.EndToEnd.RouteForeignClosuresAt then
      premises := premises.push nestedClosuresPremise
    if domain.isAppOf ``CertiLean.EndToEnd.Closing.BuiltClosuresRun then
      premises := premises.push builtClosuresPremise
    rest := body.consumeMData
  return premises

/-- `form` with the premises `others` at any other memory than its reached ones, in the runtime scope
too, whose text ends with them (`countedReachedScopeUnder`, `staticReachedScopeUnder`). -/
def ClaimForm.withOthers (form : ClaimForm) (others : Array String) : ClaimForm :=
  match form.reached? with
  | some reached =>
      let under (premises : Array String) := "under " ++ " and ".intercalate premises.toList
      { form with
        scope := form.scope.replace (under reached.others) (under others)
        reached? := some { reached with others } }
  | none => form

/-- The form of the statement of the theorem `selected` (`claimForm?`). At a reached claim of the
counted route, `selected = n_reached` or `n_reached_complete` with the whole tie at any other
memory (`routeTiePremise`), those premises are the ones of the statement of the claim `n` at any
memory, which names the switches of the tie; they stay the whole tie when there is no such claim.
-/
def claimFormOf? (env : Environment) (selected : Name) (type : Expr) : Option ClaimForm :=
  (claimForm? env type).map fun form =>
    let whole := form.reached?.any (·.others.contains routeTiePremise)
    let general? : Option ClaimForm := do
      guard whole
      let .str parent name := selected | none
      let name ← ["_reached_complete", "_reached"].findSome? (name.dropSuffix? ·)
      claimForm? env (← env.find? (.str parent name.toString)).type
    match general? with
    | some general => form.withOthers general.premises
    | none => form

/-- Whether the runtime scope `scope` of a claim says that it starts with the program: at its initial
memory, or at one that its initializers and publication stores make of that. The scope of every such
claim names the initial memory, the program entry or an initial world (`claimForm?`). -/
def fromStart (scope : String) : Bool :=
  ["initial memory", "program entry", "initial world"].any fun start =>
    (scope.splitOn start).length > 1

/-- The premise that the report gives a claim from the start of the program (`fromStart`) when the
function takes an object that its memories cannot hold (`ClaimForm.covers`, `ClaimForm.withTaken`). -/
def startPremise : String :=
  "only from the start of the program (its initial memory, or after its initializers), before a \
    caller has made an object of a type that the function takes"

/-- Whether some memory of the claim can hold what a function that takes `takes` is called with. The
reached memories of a claim (`ClaimForm.reached?`, or named by its scope) hold constructor objects
and closures of a caller, and none of its strings, arrays, thunks, tasks and mutable references. The
other memories from the start of the program (`fromStart`) hold no object of a caller. Every claim
covers calls with numbers and scalars. What the claim leaves out of the calls that it covers is one of
its domains (`ArgumentDomain`): big numbers, and arrays that the types of the arguments do not show. -/
def ClaimForm.covers (form : ClaimForm) : Takes → Bool
  | .numbers => true
  | .objects _ => form.reached?.isSome || !fromStart form.scope ||
      (form.scope.splitOn "every memory reached").length > 1
  | .arrays => form.reached?.isNone && !fromStart form.scope

/-- `form` for a function that takes `takes`. When its memories cannot hold them
(`ClaimForm.covers`), the claim says nothing there of such a call. Its premises are then those at
any other memory too, and `startPremise` when it has no part at another memory. So the report never
takes a claim that covers no such call for one without premises. -/
def ClaimForm.withTaken (form : ClaimForm) (takes : Takes) : ClaimForm :=
  if form.covers takes then form else
    let more := match form.reached? with
      | some reached => reached.others
      | none => if form.premises.isEmpty then #[startPremise] else #[]
    { form with premises := form.premises ++ more.filter (!form.premises.contains ·) }

/-- What the scope of a claim over `closureRuntime` adds: the claim is at every bound on the nesting
of the calls of the closures that the module builds. Empty for a claim over another runtime. -/
def closureNestingScope (type : Expr) : String :=
  let nested := type.find? (·.isConstOf ``CertiLean.CompCert.V318.Concrete.Runtime.closureRuntime)
  if nested.isSome then
    "; at every bound on the nesting of the calls of the closures that the module builds"
  else ""

/-- Read the premise report, runtime scope and reached-memory restrictions from one statement
(`claimFormOf?`, `treesForm?` for a claim from argument trees and `returnsForm?` for a return
claim), for a function that takes `takes` (`ClaimForm.withTaken`). -/
def claimReportWithReached (env : Environment) (selected : Name)
    (takes : Takes := .numbers) :
    (Option (Array String) × String) × Option ReachedMemories :=
  match env.find? selected with
  | none => ((none, s!"no theorem {selected}"), none)
  | some info =>
      match (claimFormOf? env selected info.type).map (·.withTaken takes) with
      | some form => ((some (form.premises ++ namedRunPremises info.type),
          form.scope ++ closureNestingScope info.type),
          form.reached?)
      | none => match (treesForm? info.type).orElse fun _ => returnsForm? env info.type with
        | some (premises, scope) => ((some (premises ++ namedRunPremises info.type), scope), none)
        | none => ((none, s!"unclassified statement \
            {(info.type.consumeMData.getForallBody.consumeMData.getAppFn.constName?).getD
              Name.anonymous}"), none)

/-- Read the premises and runtime scope of the selected theorem from the same statement.
An absent theorem or an unclassified head has no premise report, not a report of no premises. -/
def claimReport (env : Environment) (selected : Name) : Option (Array String) × String :=
  (claimReportWithReached env selected).1

/-- The names of the claims from reached memories of the certified function whose refinement theorem
is `refines`, the one that the report takes first at the front (`claimTheorem`): from the memories
where each constructor object has all its scalar fields, and from every reached memory. -/
def reachedNames (refines : Name) : List Name :=
  let reached := refines.appendAfter "_reached"
  [reached.appendAfter "_complete", reached]

/-- The theorem whose statement the report classifies for the certified function whose refinement
theorem is `refines`: the theorem `refines_reached` named after it (`Name.appendAfter`) when there
is one, the claim `refines` from the memories reached from an initial memory
(`EndToEnd.CountedReachedRuns`, `EndToEnd.WarmCountedStaticReachedAt`,
`Closing.WarmModuleCountedStaticReachedAt`; `Tactic.Certify.CountedInitialClaim.addClaims`,
`ShapedReached.add?`, `WarmReached.add?`), and `refines` otherwise. A body that reads scalar
fields has the claim `refines_reached_complete` too, which is taken before `refines_reached`: it
holds at fewer memories, where each constructor object is placed with all its scalar fields, and
has no premise on them (`claimFilled?` gives the other one). A reached claim with premises
does not take the place of a claim `refines` that has none (`Closing.WarmModuleClosedCellRuns`, from
the initial memory with each once cell holding the value of its initializer, whose reached claim
asks for warm cells): the report then lists it beside `refines`. Outside that case
`f.certified.refines` maps to `f.certified.refines_reached`, `f.certified.typed` to
`f.certified.typed_reached`, and a side claim such as `f.certified.owned_big` with no reached claim
to itself. The claim from the initial memory
of the program at an entry with scalar parameters, `refines_reached_initial`, is a corollary of
`refines_reached` at one memory; the report lists it beside the reached claim
(`claimReachedInitial?`), never in its place. With `generated? = some names`, the names of the
theorems the certification added (`addedTheorems`), `refines_reached` is taken only when it
is among them, never by its name alone: a constant of such a name that certify did not generate
is not the claim of the function. In place of the claim `m` so selected, the claim `m_assumed`
named after it, under the same conditions (`Tactic.Certify.Assumed.add?`): `m` under the assumption
that the arguments represent Lean values of the parameter types in place of its premise on them,
which gives `m` again; or, for a claim of the array route, the run from the objects that the
arguments reach, under the assumption that each is the C object of `lean.h`, which does not give
`m` again. When the certification states `refines` itself under the assumption beside
`refines_reached`, the report reads `refines_assumed`. With `arrays`, for a function that takes an
array, a string, a thunk, a task or a mutable reference, the claim is `refines` (or
`refines_assumed`) and never `refines_reached`, whose memories hold no such object: the rule of
`Tactic.Certify.Assumed.source`, on every route. -/
def claimTheorem (env : Environment) (refines : Name) (generated? : Option (Array Name) := none)
    (arrays : Bool := false) : Name :=
  let found (name : Name) := match generated? with
    | some generated => generated.contains name
    | none => env.contains name
  let free (claim : Name) := (claimReport env claim).1 == some #[]
  let selected := match (reachedNames refines).find? found with
    | some reached => if !arrays && (free reached || !free refines) then reached else refines
    | none => refines
  (([selected, refines].map (·.appendAfter "_assumed")).find? found).getD selected

/-- The claim `refines_reached` of a body that reads scalar fields, from every reached memory
where every scalar field is set, beside its claim `refines_reached_complete`, which `claimTheorem`
takes, when the certification added both (`added`); none otherwise. -/
def claimFilled? (refines : Name) (added : Array Name) : Option Name :=
  let reached := refines.appendAfter "_reached"
  if added.contains (reached.appendAfter "_complete") && added.contains reached then some reached
  else none

/-- The predicates of the claims of the counted route from filled once cells with the runs of the
initializers as their hypothesis, for a module without closures and for every module. -/
def filledClaimHeads : List Name :=
  [``CertiLean.EndToEnd.CountedFilledCellRuns, ``CertiLean.EndToEnd.FilledCellRuns]

/-- The predicates of these claims with the initializers evaluated, so without that hypothesis. -/
def evaluatedClaimHeads : List Name :=
  [``CertiLean.EndToEnd.CountedEvaluatedCellRuns, ``CertiLean.EndToEnd.EvaluatedCellRuns]

/-- The once cells whose initializers run by the hypothesis of the theorem `claim`, in the order of
these runs, when it is a claim from filled once cells with that hypothesis (`filledClaimHeads`,
`initializerCells?`), empty for another one: the claim is for the terminating source runs of their
initializers, and certify does not show that they terminate. -/
def initializersRun (env : Environment) (claim : Name) : Array Name := Id.run do
  let some info := env.find? claim | return #[]
  let body := info.type.consumeMData.getForallBody.consumeMData
  unless filledClaimHeads.any body.isAppOf do return #[]
  return (initializerCells? env body.getAppArgs).getD #[]

/-- Whether the theorem `claim` is a claim of the counted route from its filled once cells, with the
runs of the initializers as its hypothesis (`filledClaimHeads`, `initializersRun`) or with the
initializers evaluated (`evaluatedClaimHeads`). -/
def fromFilledCells (env : Environment) (claim : Name) : Bool :=
  (env.find? claim).any fun info =>
    let body := info.type.consumeMData.getForallBody.consumeMData
    (filledClaimHeads ++ evaluatedClaimHeads).any body.isAppOf

/-- The theorem that gives the report its premises and its scope: the claim `selected` of the
certified function (`claimTheorem`), or one of two claims from the start of the program beside it
that the certification added (`generated`):

* when `selected` has a premise or certify does not classify it, the claim `refines_initial_cells`
  from the filled once cells (`Tactic.Certify.withFilledCells`), when it has no premise, or when its
  premises are some of those of `selected` and not all, as for a module that applies closures. Unless
  certify evaluates the initializers, that claim has a hypothesis of another kind, which the report
  states in a field of its own (`initializersRun`);
* when `selected` is a claim from reached memories, the claim `refines_initial_statics` from the
  static objects of the program (`Tactic.Certify.StaticInitial.add`), when its premises are some of
  those of `selected` and not all. Its memories are reached by the same steps, from the initial
  memory of the program, where the globals of the closed terms hold their objects. It never takes
  the place of a claim from every memory.

A claim without a premise stays the one that the report states. -/
def reportedTheorem (env : Environment) (selected : Name) (generated : Array Name) : Name :=
  let filled := selected.getPrefix ++ `refines_initial_cells
  let statics := selected.getPrefix ++ `refines_initial_statics
  let free (claim : Name) := (claimReport env claim).1 == some #[]
  let ((premises?, _), reached?) := claimReportWithReached env selected
  -- The premises of `claim` are some of those of `selected`, and not all.
  let fewer (claim : Name) : Bool := match premises?, (claimReport env claim).1 with
    | some premises, some left => left.all premises.contains && left.size < premises.size
    | _, _ => false
  if generated.contains filled && !free selected && (free filled || fewer filled) &&
      fromFilledCells env filled then filled
  else if generated.contains statics && reached?.isSome && fewer statics then statics
  else selected

/-- The claims that the report of a certified function lists beside its principal claim `principal`,
each with its role, when the certification added them (`generated`); `certified` is the namespace of
the certificates and `refines` the principal claim of the decision.

* When `principal` is another theorem than `certified.refines`: `certified.refines`, the claim at
  any memory (`general`), and its claims from reached memories (`generalReached`) and from argument
  trees (`generalTrees`). The decision states them too, with other premises or at more memories.
* When the report puts `certified.refines` in the place of `refines` (`reportedClaim`): `refines`,
  the claim from the start of the program (`start`).
* The claim from the filled once cells (`initialCells`) and the one from the static objects of the
  program (`initialStatics`), when it is none of these. -/
def besideClaims (certified refines principal : Name) (generated : Array Name) :
    List (String × Name) :=
  let general := certified ++ `refines
  let reached := reachedNames general ++ [(general.appendAfter "_reached").appendAfter "_initial"]
  let generals := if principal == general then [] else
    [("general", general)] ++ reached.map ("generalReached", ·) ++
      (claimTrees? general generated).toList.map ("generalTrees", ·)
  let cells := certified ++ `refines_initial_cells
  let claims := generals ++ (if refines == principal then [] else [("start", refines)]) ++
    (if cells == refines then [] else [("initialCells", cells)]) ++
    [("initialStatics", certified ++ `refines_initial_statics)]
  claims.filter fun (_, claim) => claim != principal && generated.contains claim

/-- A domain that the report gives a claim at reached memories or from the start of the program: what
these memories cannot hold of an argument, while the claim covers other calls of the function. -/
inductive ArgumentDomain where
  /-- For a function that takes a `Nat` or an `Int`. These memories hold no big number of a caller, so
  the claim is for the numbers that `lean.h` keeps in a boxed scalar on a 64-bit target
  (`LEAN_MAX_SMALL_NAT`, `LEAN_MIN_SMALL_INT`, `LEAN_MAX_SMALL_INT`). -/
  | reachedNumbers
  /-- For a function that takes a value of a type variable or a function value, itself or in a field
  (`Takes.objects`). It can hold an array that the type of the argument does not show, as a list of
  arrays does at a type variable, and these memories hold none of a caller. -/
  | reachedValues
  deriving BEq, Repr, Inhabited

/-- The name of the domain, the same in every report. The JSON report has the names of the domains of a
claim in the field `argumentDomains`, so a tally can count each. -/
def ArgumentDomain.name : ArgumentDomain → String
  | .reachedNumbers => "reachedNumbers"
  | .reachedValues => "reachedValues"

/-- What the domain says, for the plain report and the field `domains` of the JSON report. -/
def ArgumentDomain.text (domain : ArgumentDomain) : String :=
  s!"{domain.name}: " ++ match domain with
  | .reachedNumbers =>
      "a Nat that the function takes is below 2^63 and an Int from -2^31 to 2^31 - 1 \
        (the memories of the claim hold no big number of a caller)"
  | .reachedValues =>
      "a value of a type variable and a function value that the function takes hold no array, string, \
        thunk, task, mutable reference or big number (the memories of the claim hold none of a caller)"

/-- What the report states of the claim of a certified function (`reportedClaim`). -/
structure ReportedClaim where
  /-- The claim that the report puts first: the principal claim of the decision, or the claim at any
  memory in its place. -/
  principal : Name
  /-- The theorem that gives the premises and the scope (`claimTheorem`, `reportedTheorem`). -/
  reported : Name
  /-- The claim that the report names beside `principal`: the one that it reads in its place, or the
  reached claim that it leaves for `principal`. -/
  beside? : Option Name
  /-- Its premises, none when certify does not classify it. -/
  premises? : Option (Array String)
  /-- Its runtime scope. -/
  scope : String
  /-- The reached memories that its statement names, with the premises at any other memory. -/
  memories? : Option ReachedMemories
  /-- What its memories cannot hold of the arguments. -/
  domains : Array ArgumentDomain
  /-- The claims that the report lists beside the principal one (`besideClaims`). -/
  others : List (String × Name)

/-- What the report states of the claim of the certified function `function` whose refinement
theorem is `refines`, among the theorems `generated` that the certification added. One rule holds
for every route: a claim without premises is reported as one only when its memories can hold what
the function takes (`takenBy`, `ClaimForm.covers`).

* When those of `refines` cannot and the certification has the claim `certified.refines` at any
  memory, the report puts that one first (`ReportedClaim.principal`) and lists `refines` beside it.
* The premises and the scope are those of the theorem that `claimTheorem` and `reportedTheorem` take
  for the claim put first. For a function that takes an array, a string, a thunk, a task or a
  mutable reference it is the claim at any memory, and the reached claim is listed beside it.
* When no claim is left whose memories can hold the arguments, the premise says so
  (`ClaimForm.withTaken`).

A claim at reached memories or from the start of the program has the domain `reachedNumbers` when the
function takes a `Nat` or an `Int`, and the domain `reachedValues` when it takes a value of a type
variable or a function value. It has none when the function takes an array or one of the other objects
that no reached memory holds: the claim is then the one at any memory. -/
def reportedClaim (function refines : Name) (generated : Array Name) : MetaM ReportedClaim := do
  let env ← getEnv
  let certified := function ++ `certified
  let takes ← takenBy function
  let covers := ((env.find? refines).bind (claimFormOf? env refines ·.type)).all (·.covers takes)
  let general := certified ++ `refines
  let principal := if !covers && generated.contains general then general else refines
  let arrays := takes == .arrays
  let selected := claimTheorem env principal (some generated) arrays
  let reported := if arrays then selected else reportedTheorem env selected generated
  let ((premises?, scope), memories?) := claimReportWithReached env reported takes
  let bounded := !arrays && (memories?.isSome || fromStart scope)
  let numbers := bounded && (← Assumed.takes Assumed.numberTypes function) == .something
  let domains := (if numbers then #[.reachedNumbers] else #[]) ++
    if bounded && takes matches .objects true then #[.reachedValues] else #[]
  let beside? := if selected != principal then some selected
    else (reachedNames principal).find? generated.contains
  return { principal, reported, beside?, premises?, scope, memories?, domains
           others := (besideClaims certified refines principal generated).filter
             (some ·.2 != beside?) }

/-- The premises of each of the claims `claims` (its role in the report and its theorem), each read
off its own statement (`claimReport`): none for a theorem that certify does not classify, not a
report of no premises. The report lists them for the claims of a verdict whose premises
`Entry.premises` does not give. -/
def listedPremises (env : Environment) (claims : List (String × Name)) :
    Array (String × Name × Option (Array String)) :=
  claims.eraseDups.toArray.map fun (role, claim) => (role, claim, (claimReport env claim).1)

/-- The runtime scope of each of the claims `claims` (as for `listedPremises`), read off its own
statement (`claimReport`), none for a theorem that certify does not classify: the memories from
which a claim runs, which its premises alone do not say. -/
def listedScopes (env : Environment) (claims : List (String × Name)) : Array (Name × String) :=
  (claims.map (·.2)).eraseDups.toArray.filterMap fun claim =>
    match claimReport env claim with
    | (some _, scope) => some (claim, scope)
    | (none, _) => none

/-- The claims of `claims` (as for `listedPremises`) from filled once cells, each with the cells whose
initializers run by its hypothesis (`initializersRun`). That hypothesis is none of its premises, so the
report lists it beside them. -/
def listedRuns (env : Environment) (claims : List (String × Name)) : Array (Name × Array Name) :=
  (claims.map (·.2)).eraseDups.toArray.filterMap fun claim =>
    let cells := initializersRun env claim
    if cells.isEmpty then none else some (claim, cells)

/-- The premises of the claim of the certified function whose refinement theorem is `refines`, in
`env`, the environment where certify proved it (`claimForm?` of `claimTheorem` at the generated
names `generated?`, without `arrays`; `reportedClaim` is what the report states): none when there
is no such theorem or certify does not classify its statement. -/
def claimPremises (env : Environment) (refines : Name) (generated? : Option (Array Name) := none) :
    Option (Array String) :=
  (claimReport env (claimTheorem env refines generated?)).1

/-- The runtime scope of the claim of the certified function whose refinement theorem is `refines`
(`claimForm?`): `no theorem <refines>` when there is none, and
`unclassified statement <head>` when certify does not classify its statement, whose head constant
after the leading binders is `<head>`. -/
def claimScope (env : Environment) (refines : Name) (generated? : Option (Array Name) := none) :
    String :=
  (claimReport env (claimTheorem env refines generated?)).2

/-- The reached memories of the claim of the certified function whose refinement theorem is
`refines` and its premises at any other memory (`ClaimForm.reached?` of `claimTheorem` at the
generated names `generated?`): none when there is no such theorem, certify does not classify its
statement or the claim is not from the reached memories. -/
def claimReached? (env : Environment) (refines : Name) (generated? : Option (Array Name) := none) :
    Option ReachedMemories :=
  (claimReportWithReached env (claimTheorem env refines generated?)).2

/-- The claim from the initial memory of the program of the certified function whose refinement
theorem is `refines`, at an entry with scalar parameters: the theorem `refines_reached_initial`
named after the reached claim `refines_reached` (`EndToEnd.ScalarEntry` of
`EndToEnd.CountedReachedInitialRuns`, `ShapedReached.addInitial?`), with the premises and the
scope of its statement (`claimForm?`), when there is one and certify classifies it; none
otherwise. With `generated? = some names` it is taken only when it is among the names of the
theorems the certification added (`addedTheorems`). It is reported beside the claim of
`claimTheorem` (from every reached memory, with its premises at any other memory), whose
corollary at the initial memory it is. -/
def claimReachedInitial? (env : Environment) (refines : Name)
    (generated? : Option (Array Name) := none) : Option (Name × Array String × String) :=
  let initial := (refines.appendAfter "_reached").appendAfter "_initial"
  let found := match generated? with
    | some generated => generated.contains initial
    | none => env.contains initial
  if found then
    match claimReportWithReached env initial with
    | ((some premises, scope), _) => some (initial, premises, scope)
    | _ => none
  else none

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
  /-- The bridge phase compared the recording with Lean's emitter on a constructed file: the C
  file of the module with the bodies of the functions of other modules that certify linked into
  it (`Decide.linkCallees`), which certify recompiled from the mono-phase declarations that their
  modules store; on its sections alone, as for `adapted`, when the recording is cut (`cut`). The
  C text is that of the constructed file, not of the module's C file: nothing compares the linked
  bodies with the object code of their modules, so the certificate says nothing about the
  module's C file linked with that object code. -/
  | linked (cut : Bool)
  deriving BEq, Repr

/-- The bridge comparison of the function with the verdict `verdict`, none when it is not
certified: `header` when the header route certified it (the fragment `headerFragment`, which no
other route gives), otherwise `linked cut` when certify linked functions of other modules into its
C file (`linked`), `adapted` when its recording is cut (`cut`) and `exact` when neither.
certify reaches the certified verdict of every route other than the header route only after the
bridge phase. -/
def BridgeComparison.ofVerdict? (verdict : Verdict) (cut : Bool) (linked : Bool := false) :
    Option BridgeComparison :=
  match verdict with
  | .certified certified =>
      some (if certified.fragment == headerFragment then .header
        else if linked then .linked cut else if cut then .adapted else .exact)
  | .rejected _ => none

/-- The line of the plain report under a certified function whose recording the bridge phase
compared with Lean's emitter on its sections alone (`BridgeComparison.adapted`, `claimLines`). -/
def adaptedLine : String :=
  "  bridge: adapted (compared with Lean's emitter on its sections alone, with the declarations of \
    the closed terms whose chains the recording leaves out turned into their once cells, slots and \
    initializer prototypes, not with emitCForDecls)"

/-- The line of the plain report under a certified function whose C file has the bodies of
functions of other modules that certify linked into it (`BridgeComparison.linked`, `claimLines`),
on the sections alone when the recording is cut (`cut`). -/
def linkedLine (cut : Bool) : String :=
  s!"  bridge: linked (compared with Lean's emitter on the C file of the module with the bodies \
    of the linked functions of other modules, which certify recompiled from the mono-phase \
    declarations that their modules store{if cut then ", on its sections alone" else ""}; the \
    certificate is about that file, not about the module's C file linked with the object code \
    of those modules)"

/-- The line of the plain report under a certified function whose claim certify does not
classify (`claimForm?`, `claimLines`). -/
def unclassifiedLine : String :=
  "  claim: unclassified (certify does not read the premises of this statement; they are those \
    of the theorem, and the report lists none)"

/-- The line of the plain report under a certified function whose claim has the witness of
`closureInitialScope` (`initialLines`): its caller conditions hold at the initial memory of the
program, and they stay premises of the call. -/
def closureInitialLine : String :=
  "  initial: CountsReady entry and EmbeddedClosureHeapRelation caller hold at the initial memory, \
    at a source state with no object (ClosureHeapInitial); they stay premises of the call"

/-- The line of the plain report under a certified function whose claim has the scope
`closureReachedScope` (`initialLines`): the memories of its run, where the memory invariant is
derived under the restriction of the construction histories to emitted closure placements and
constructor objects, and the caller conditions at any other memory. -/
def closureReachedLine : String :=
  "  reached: the call runs from every memory reached from the initial memory by emitted closure \
    placements and constructor objects (ClosureEntryReached; the initial memory of every closing \
    input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld), where the \
    memory invariant is derived under that restriction of the construction histories; from any \
    other memory CountsReady entry and EmbeddedClosureHeapRelation caller stay premises of the \
    call"

/-- The line of the plain report under a certified function whose claim has the scope
`closureReachedFitScope` (`initialLines`): `closureReachedLine`, with the counts that fit at every
reached memory. -/
def closureReachedFitLine : String :=
  "  reached: the call runs from every memory reached from the initial memory by emitted closure \
    placements and constructor objects (ClosureEntryReached; the initial memory of every closing \
    input is one, ClosureEntryReached.of_found at Closing.Input.emptyInitialWorld), where the \
    memory invariant is derived under that restriction of the construction histories and \
    CountsFit entry is proved (ClosureEntryReached.countsFit); from any other memory CountsFit \
    entry, CountsReady entry and EmbeddedClosureHeapRelation caller stay premises of the call"

/-- The line of the plain report under a certified function whose claim has the scope
`closureRootsScope` (`initialLines`): the two runs without `ArgumentsReady entry`, at kept
arguments laid out from the initial memory (`InitialLayout`) and at kept arguments reached as roots
(`ClosureRootsReached`), and the memories where `ArgumentsReady entry` stays a premise. -/
def closureRootsLine : String :=
  s!"  reached: the call runs without ArgumentsReady entry when the kept arguments are the values \
    of a layout of argument trees that fit (boxed scalars, constructor objects and closures, each \
    closure with fewer than 2^16 fixed arguments and only with closures in the release cascade, \
    ArgumentTree.Fits) by emitted constructor and closure allocations from the source state of \
    the initial memory (InitialLayout, InitialLayout.argumentsReady; {zeroScalars}), from every \
    memory reached from the initial memory by emitted closure placements and constructor objects \
    with the source state of that layout (ClosureEntryReached), where CountsFit entry is proved; \
    and when the source state, the memory and the kept arguments are reached together as roots of \
    emitted constructor and closure allocations from the initial ones (ClosureRootsReached; \
    {zeroScalars}); at other kept arguments, from every such reached memory, ArgumentsReady entry \
    stays a premise of the call, and from any other memory ArgumentsReady entry, CountsFit entry, \
    CountsReady entry and EmbeddedClosureHeapRelation caller do"

/-- The line of the plain report under a certified function whose claim has the scope
`closureSpinesRootsScope` or `closureContractsSpinesLayoutScope` (`initialLines`): the run at kept
arguments laid out from the initial memory without `ParametersSpines entry` when the arguments of
the spine parameters are spine trees among them, and where `ParametersSpines entry` stays a
premise. -/
def closureSpinesLine : String :=
  s!"  spines: at kept arguments laid out from the initial memory (InitialLayout; {zeroScalars}), \
    the call runs \
    without ParametersSpines entry when {spineTreesCondition} (InitialLayout.parametersSpines); at \
    other kept arguments and from any other memory ParametersSpines entry stays a premise of the \
    call"

/-- The lines of the plain report under a certified function from the runtime scope `scope` of its
claim (`claimScope`): `closureInitialLine` when the scope ends with `closureInitialScope`,
`closureRootsLine` and `closureSpinesLine` when it ends with `closureSpinesRootsScope`,
`closureSpinesLine` when it ends with `closureContractsSpinesLayoutScope`, `closureRootsLine` when
it ends with `closureRootsScope` (which ends with `closureReachedFitScope`, so it is tested first;
`closureSpinesRootsScope` ends with it, so that one is tested before), `closureReachedLine` when it
ends with `closureReachedScope`, `closureReachedFitLine` when it ends with
`closureReachedFitScope`, none otherwise. -/
def initialLines (scope : String) : Array String :=
  if scope.endsWith closureInitialScope then #[closureInitialLine]
  else if scope.endsWith closureSpinesRootsScope then #[closureRootsLine, closureSpinesLine]
  else if scope.endsWith closureContractsSpinesLayoutScope then #[closureSpinesLine]
  else if scope.endsWith closureRootsScope then #[closureRootsLine]
  else if scope.endsWith closureReachedScope then #[closureReachedLine]
  else if scope.endsWith closureReachedFitScope then #[closureReachedFitLine] else #[]

/-- The line of the plain report under a certified function that states the runtime scope `scope` of
its claim (`claimScope`), the text of the field `level1Scope` of the JSON report; none for a
function that is not certified, whose scope is empty. -/
def scopeLines (scope : String) : Array String :=
  if scope.isEmpty then #[] else #[s!"  scope: {scope}"]

/-- The lines of the plain report under a certified function whose claim holds from the memories
reached from an initial memory (`reached? = some reached`, `claimReached?`): `  reached: r`, the
predicate of those memories, and `  other memories: p`, every premise of the claim at any other
memory; none otherwise. -/
def reachedLines (reached? : Option ReachedMemories) : Array String :=
  match reached? with
  | some reached =>
    #[s!"  reached: {reached.predicate}",
      s!"  other memories: {", ".intercalate reached.others.toList}"]
  | none => #[]

/-- The fields of the JSON report of a certified function from the same data as `reachedLines`:
`reachedScope`, the predicate of the reached memories, and `otherMemoryPremises`, every premise at
any other memory; none when the claim is not from the reached memories. -/
def reachedFields (reached? : Option ReachedMemories) : List (String × Lean.Json) :=
  match reached? with
  | some reached =>
    [("reachedScope", Lean.toJson reached.predicate),
      ("otherMemoryPremises", Lean.toJson reached.others)]
  | none => []

/-- The lines of the plain report under a certified function, after its verdict line, from the
premises `premises` of its claim (`claimPremises`), the domains `domains` of the source steps of
its calls (`Tactic.Header.stepDomains`, `claimDomains`) and of its default arms
(`defaultArmDomains`), its bridge comparison `bridge?`
(`BridgeComparison.ofVerdict?`) and whether certify classifies its claim (`classified`):
`unclassifiedLine` when it does not, `  premise: p` for each premise, then `  domain: d` for each
domain, then `adaptedLine` when adapted and `linkedLine` when linked. A function of the header
route has no line of its comparison: its verdict line names the fragment `header` and the header
row. -/
def claimLines (premises domains : Array String) (bridge? : Option BridgeComparison)
    (classified : Bool) : Array String :=
  (if classified then #[] else #[unclassifiedLine]) ++
    premises.map (s!"  premise: {·}") ++ domains.map (s!"  domain: {·}") ++
    (match bridge? with
      | some .adapted => #[adaptedLine]
      | some (.linked cut) => #[linkedLine cut]
      | _ => #[])

/-- The fields of the JSON report of a function from the same data as `claimLines`:
`"claim": "unclassified"` when certify does not classify its claim, `premises` and `domains` when
they are not empty, and `"bridge": "adapted"`, `"bridge": "header"`, `"bridge": "linked"` or
`"bridge": "linked-adapted"` (`BridgeComparison.linked`, not cut or cut) at those comparisons: a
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
      | some (.linked cut) => [("bridge", toJson (if cut then "linked-adapted" else "linked"))]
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
the layouts `layouts` of its claim (`claimLayouts`): `  layouts: t` for each local
(`layoutsText`). -/
def layoutLines (layouts : Array (Name × List ConstructorLayout)) :
    Array String :=
  layouts.map fun (localName, layouts) => s!"  layouts: {layoutsText localName layouts}"

/-- The fields of the JSON report of a function from the same data as `layoutLines`: `layouts`, the
texts of `layoutsText`, when not empty. -/
def layoutFields (layouts : Array (Name × List ConstructorLayout)) :
    List (String × Json) :=
  if layouts.isEmpty then []
  else [("layouts", toJson (layouts.map fun (localName, layouts) =>
    layoutsText localName layouts))]

/-- Whether the claim whose refinement theorem is `refines`, in `env`, places the arguments of its
calls by a heap image: its runtime scope (`claimScope`) is `coveredScope` or `coveredFromScope`,
the scopes of the claims of the covered routes. -/
def imageClaim (env : Environment) (refines : Name) : Bool :=
  let scope := claimScope env refines
  scope == coveredScope || scope == coveredFromScope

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
`  parameter layouts: t` for each parameter (`layoutsText`). -/
def parameterLines (parameters : Array (Name × List ConstructorLayout)) : Array String :=
  parameters.map fun (parameter, layouts) =>
    s!"  parameter layouts: {layoutsText parameter layouts}"

/-- The fields of the JSON report of a function from the same data as `parameterLines`:
`parameterLayouts`, the texts of `layoutsText`, when not empty. -/
def parameterFields (parameters : Array (Name × List ConstructorLayout)) :
    List (String × Json) :=
  if parameters.isEmpty then []
  else [("parameterLayouts", toJson (parameters.map fun (parameter, layouts) =>
    layoutsText parameter layouts))]

end CertiLeanCertify

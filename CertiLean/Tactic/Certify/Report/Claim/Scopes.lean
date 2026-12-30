/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Report.Claim.Premises

/-!
# The scopes of the claims, in words

The text of each scope that the report of `lake exe certify` states, the memories that a claim starts from
(`ReachedMemories`), and the layouts of the claims on covered objects.
-/

public meta section

open Lean Elab Meta
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify
open CertiLean.Tactic.Header.Inline (scalarPremise? taskPremise)

namespace CertiLeanCertify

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
def afterCellsScope (scalars : Bool) (objects := "once cells") : String :=
  s!", from every memory reached from the one that the initializers of the {objects} fill" ++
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
(`ClaimMemories.reached`): `predicate`, the predicate of the reached memories, and `others`, every
premise of the claim at any other memory. `claimForm?` builds it with the runtime scope of the
claim, whose text ends with the same premises, and the plain report prints it as the lines
`  reached: ...` and `  other memories: ...` (`reachedLines`), the JSON report as the fields
`reachedScope` and `otherMemoryPremises` (`reachedFields`), both from these fields. -/
structure ReachedMemories where
  /-- The predicate of the reached memories, as the report names it. -/
  predicate : String
  /-- The premises of the claim at any other memory, as the report names them. -/
  others : Array String
  /-- Whether they hold the objects of a caller of every kind, its strings, arrays, thunks and
  references too, and not only its constructor objects and closures. -/
  everyKind : Bool := false
  deriving BEq, Repr, Inhabited

/-- Counted placements admit fresh blocks with opaque payloads as well as
constructor and closure placements. -/
def ReachedMemories.placed : ReachedMemories where
  predicate := "CountedPlacement"
  others := #["CountsReady entry"]
  everyKind := true

/-- A placement for a closure module must use the module's own code map. -/
def ReachedMemories.closurePlaced : ReachedMemories where
  predicate := "CountedPlacement"
  others := #["CountsReady entry", "EmbeddedClosureHeapRelation caller"]
  everyKind := true

/-- The memories of the claims over finite graphs of caller objects, under the name `predicate`: a graph
has arrays, strings, thunks and references beside constructor objects and closures. The premises at any
other memory are those of the whole tie. -/
def ReachedMemories.graph (predicate : String) (others : Array String) : ReachedMemories :=
  { predicate, others, everyKind := true }

/-- The memories of the claim of a ground reader after allocations of a caller
(`EndToEnd.GroundCallerRefines`): every block of the initial memory is as it was there, and the fresh
blocks can hold every object of a caller, big numbers too (`extendedMemories`). The claim does not cover a
memory in which a global of the program has another content, so its two conditions are the premises at
any other memory. -/
def ReachedMemories.kept : ReachedMemories where
  predicate := "PreservesExistingBlocks"
  others := #["start.Extends allocation", "initial.PreservesExistingBlocks entry"]
  everyKind := true

/-- The memories of the counted claims from the memories reached from the initial memory
(`countedReachedScopeUnder`): `ClosureEntryReached`, with `CountsReady entry` and the premises
`more` at any other memory (`readPremise` for the claims of the modules with reads of the `Array`
table, `EndToEnd.CountedReachedRuns.of_array`, which derives the read tie at the reached memories
only). -/
def ReachedMemories.counted (more : Array String := #[]) : ReachedMemories where
  predicate := "ClosureEntryReached"
  others := #["CountsReady entry"] ++ more

/-- The memories of the counted warm claims from the memories reached from an initial world with
statics (`staticReachedScopeUnder`): `ClosureStaticReached`, with `CountsReady entry` and the
premises `more` at any other memory (`routeTiePremise` for the claims of the counted route). -/
def ReachedMemories.static (more : Array String := #[]) : ReachedMemories where
  predicate := "ClosureStaticReached"
  others := #["CountsReady entry"] ++ more

/-- The memories of the claims of the counted route for a body that reads scalar fields
(`completeReachedScopeUnder`): `CompleteFrom`, with `CountsReady entry` and the premises `more` at
any other memory. -/
def ReachedMemories.complete (more : Array String := #[]) : ReachedMemories where
  predicate := "CompleteFrom"
  others := #["CountsReady entry"] ++ more

/-- The memories of the closure claims whose kept arguments are laid out by emitted constructor
and closure allocations from the initial memory (`closureRootsScope`,
`closureContractsLayoutScope`): `InitialLayout`, with `ArgumentsReady entry`, `CountsFit entry`,
`CountsReady entry`, `EmbeddedClosureHeapRelation caller` and the premises `more` at any other
memory (`MpzTied caller` for the claim with contract calls). -/
def ReachedMemories.layout (more : Array String := #[]) : ReachedMemories where
  predicate := "InitialLayout"
  others := #["ArgumentsReady entry", "CountsFit entry", "CountsReady entry",
    "EmbeddedClosureHeapRelation caller"] ++ more

/-- Kept roots are built by the source history, and the target count words
and closure blocks are built by the placement. -/
def ReachedMemories.ownedPlaced : ReachedMemories where
  predicate := "CountedPlacement with OwnedLayout"
  others := ReachedMemories.layout.others
  everyKind := true

/-- The memories of the closure claims whose second part runs from every reached memory
(`closureReachedScope`, `closureReachedFitScope`, `closureUnkeptScope`,
`closureContractsReachedScope`): `ClosureEntryReached`, with `CountsReady entry`,
`EmbeddedClosureHeapRelation caller` and the premises `more` at any other memory. -/
def ReachedMemories.closure (more : Array String := #[]) : ReachedMemories where
  predicate := "ClosureEntryReached"
  others := more ++ #["CountsReady entry", "EmbeddedClosureHeapRelation caller"]

/-- The memories that the run of a claim starts from, as far as they decide which objects of a caller they
can hold. Every form states its own (`claimForm?`), so that nothing reads them off the text of the
scope. -/
inductive ClaimMemories where
  /-- Every memory that meets the premises of the claim, so also one with any object of a caller. -/
  | any
  /-- The start of the program: its initial memory, or what its initializers and the stores of the
  returned values make of it. No object of a caller is in it. -/
  | start
  /-- The memories that a caller reaches from the start of the program by placing constructor objects
  and closures. They hold none of its strings, arrays, thunks, tasks, mutable references and big
  numbers. -/
  | placed
  /-- Every memory, with the arguments placed in it as a graph of constructor objects (`ImageArguments`).
  An argument is such an object, a boxed scalar or a number that fits into a tagged word. No argument
  holds a closure, a string, an array, a thunk, a task, a mutable reference or a big number. -/
  | image
  /-- The reached memories, and any other one under the premises that they name. -/
  | reached (memories : ReachedMemories)
  deriving BEq, Repr, Inhabited

/-- The reached memories that a claim names, none for one without such a part. -/
def ClaimMemories.reached? : ClaimMemories → Option ReachedMemories
  | .reached memories => some memories
  | .any | .start | .placed | .image => none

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
    Option (Array String × String × ClaimMemories) :=
    Id.run do
  let mut premises : Array String := #[]
  let mut names : List Name := []
  let mut type := type.consumeMData
  repeat
    match type with
    | .forallE name domain body _ =>
        if !body.hasLooseBVar 0 then
          let text := premiseTermText env id names 1 false domain
          premises := premises.push
            (if name.isAnonymous || name.hasMacroScopes then text else s!"{name}: {text}")
        names := name :: names
        type := body.consumeMData
    | _ => break
  if type.getAppFn.isConstOf
      `CertiLean.CompCert.V318.Concrete.Runtime.CoveredCasesEntryRefines then
    return some (premises ++ #["ImageUnshared entry", "TaggedBelow32 entry"], coveredScope, .any)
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
      "ObjectShape.Holds layoutsOf entry"] ++ fields, coveredScope, .any)
  if !type.isAppOfArity ``Exists 2 then return none
  let .lam _ _ body _ := type.appArg!.consumeMData | return none
  let last := (lastConjunct body).consumeMData
  let shown (head : Name) : List Expr :=
    let mask := explicitBinders env head
    (last.getAppArgs.toList.zipIdx.filter fun (_, index) => mask[index]?.getD true).map (·.1)
  let warm := `CertiLean.CompCert.V318.Concrete.Runtime.CoveredEntryRefinesWarm
  let read := `CertiLean.CompCert.V318.Concrete.Runtime.ReadCallRefines
  if last.getAppFn.isConstOf `CertiLean.CompCert.V318.Concrete.Runtime.CoveredEntryRefines then
    return some (premises.push "ImageUnshared entry", coveredScope, .any)
  let warmFrom := `CertiLean.CompCert.V318.Concrete.Runtime.CoveredEntryRefinesWarmFrom
  if last.getAppFn.isConstOf warmFrom then
    let some above := (shown warmFrom)[0]? | return none
    return some (premises.push "ImageUnshared entry" ++ warmPremises env 4 above,
      coveredFromScope, .any)
  if last.getAppFn.isConstOf warm then
    let some above := (shown warm)[0]? | return none
    return some (premises.push "ImageUnshared entry" ++ warmPremises env 4 above, coveredScope,
        .any)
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
    if reached then .reached .static else .any)

/-- The cold claim of the certified function whose refinement theorem is `refines`, with the last
component of the name of its head and the premises of its statement (`coldClaimPremises`): the
theorem `refines_cold` next to it when its statement is `CertiLean.EndToEnd.OnceColdCallRefines`
(the once route, at the chain of scalar once reads of distinct closed terms at the head of the body
when no once read follows it, `Tactic.Certify.Once.refinesColdClaim`) or
`CertiLean.EndToEnd.OnceCellsCallRefines` (at an object once read at the head of the body when
no once read follows it, `Tactic.Certify.Once.refinesObjectColdClaim`), and none otherwise. -/
def claimCold? (env : Environment) (refines : Name) (rename : Name → Name := id) :
    Option (Name × String × Array String) :=
  let cold := refines.modifyBase Name.getPrefix ++ `refines_cold
  match env.find? cold with
  | some info =>
      match info.type.consumeMData.getForallBody.consumeMData.getAppFn.constName? with
      | some head@`CertiLean.EndToEnd.OnceColdCallRefines
      | some head@`CertiLean.EndToEnd.OnceCellsCallRefines =>
          some (cold, head.getString!, coldClaimPremises env info.type (rename := rename))
      | _ => none
  | none => none

/-- The claim from the initial memory of the program of the certified function whose refinement
theorem is `refines`, with the premises of its statement (`coldClaimPremises` without the caller
premise): the theorem `refines_initial` next to it when its statement is
`CertiLean.EndToEnd.OnceInitialRefines` (the once route, after the cold claim `refines_cold`,
`Tactic.Certify.Once.addInitialClaim`), and none otherwise. -/
def claimOnceInitial? (env : Environment) (refines : Name) (rename : Name → Name := id) :
    Option (Name × Array String) :=
  let initial := refines.modifyBase Name.getPrefix ++ `refines_initial
  match env.find? initial with
  | some info =>
      if info.type.consumeMData.getForallBody.consumeMData.getAppFn.constName? ==
          some `CertiLean.EndToEnd.OnceInitialRefines then
        some (initial, coldClaimPremises env info.type (caller := false) (rename := rename))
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
    lean_byte_array_size, lean_sarray_size, lean_byte_array_fget, lean_byte_array_uget, \
    lean_string_validate_utf8, lean_sarray_dec_eq and lean_byte_array_dec_lt, under the MPZ tie at \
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
(`claimPremises`): the headers of the strings, scalar arrays, files and locks that are not persistent,
the closures, and the headers and children of the arrays, thunks and references whose count is a number
are at their blocks, with these strings, scalar arrays and object arrays in blocks of the size computed
from their capacities, and with the word of a plain class at byte 8 of these files and locks. Every kind
and every count may occur.
The text names the runs of which the claim says nothing. -/
def releasedPremise : String :=
  s!"ReleasedTie caller ({DropsInitialClaim.releasedTieText})"

/-- What the reached claims with releases of owned objects say of their heaps (`claimScope`): a
memory of `ClosureEntryReached` holds constructor objects and closures only
(`ClosureEntryReached.payload_fits`). -/
def releasedReachedScope : String :=
  ", at heaps of single-threaded constructor objects and closures only: no array, string or big \
    number object and no multi-threaded count"

/-- The premise `PayloadHeaders` at the strings, scalar arrays, files and locks (`Payload.ScalarOf`) on
the caller world of the claims whose bodies may release one (`claimPremises`). -/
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
  let config := need.consumeMData
  let wrapped := config.isAppOfArity `CertiLean.CompCert.V318.Concrete.Runtime.RouteConfig.mk 2
  let writing := wrapped && !(config.getArg! 1).consumeMData.isConstOf ``Bool.false
  let need := if wrapped then (config.getArg! 0).consumeMData else config
  if !need.isAppOfArity `CertiLean.CompCert.V318.Concrete.Runtime.RouteNeeds.mk 12 then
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
      part (on 5) #[bytesPremise] ++
      part writing #["ByteSpace caller (every width-one array has an unmarked header and exact capacity that fits)",
        "ByteOwner caller (every byte array that is not persistent has a malloc size word and writable, \
          freeable storage)"] ++
      part (on 6) #["ArraysWritable caller (every array that is not persistent is writable at its block)"] ++
      part (on 0 && on 7) #["StringCaps caller (each capacity word equals the source capacity modulo 2^64)",
        "StringAreas caller (every string that is not persistent has writable storage and an ordinary header)"] ++
      part (on 8) (scalarPremise? `CertiLean.Source.Model.ScalarKind.float).toArray ++
      part (on 9) #["PayloadTie ExternalHeld caller (each file, lock or event-loop handle has its class \
        and a pointer to some C++ object at its block)"] ++
      part (on 10) #["RefsWritable caller (every reference that is not persistent is writable at its block)"] ++
      part (on 11) #[taskPremise]

/-- The contracts of the tables of standard externs, in words (`EndToEnd.routeTableEntries`, `EndToEnd.tableRunEntries`).
The text says what an answer of a foreign call is and what the claim asks of the runtime for each answer
(`Contract.includesOf_foreign_iff`). -/
def tableContracts : String :=
  "the exported Nat runtime functions, of the exact quotients of \
      Nat and Int, of the slow path of Int.natAbs, of the writes of arrays with any number of \
      references, of the reads of byte arrays including lean_byte_array_get, of \
      lean_mk_empty_byte_array, lean_byte_array_push and lean_byte_array_copy_slice, of lean_sarray_size, \
      lean_float_array_size, lean_float_array_fget and lean_float_array_uget, of the number table (conversions \
      between numbers and words, trailing-zero counts, hashes), of the exported functions on floats, of the comparison \
      of names, of the hash of strings, of IPv4 and IPv6 parsing and rendering, of panicCore, \
      of mark propagation on unmarked arrays, \
      of string construction, writes, UTF-8 conversion, comparisons and position tests, \
      of thunk, reference and finished task allocation, of the reads and writes of references, of \
      IO.Promise.resolve and IO.Promise.result?, of the calls that wait for a task (Task.get, IO.wait, \
      IO.waitAny, IO.Option.getOrBlock!), of the external helpers for unboxing \
      UInt64, USize, Float and Float32, and of the foreign calls of files, processes, sockets, locks, \
      the event loop, the environment and the clock, and those that start, cancel or inspect a task or \
      make a promise, on Linux x86-64 \
      (Source.Model.foreignCalls, with the POSIX rules for keys and paths and the error numbers of \
      Linux; an answer is a value of the declared result type: a scalar, an immediate object, a new \
      task without a value, a new promise or a tree of new objects with one reference each, where a \
      string can be an argument of the call and a handle has its class and an unnamed C++ object; for \
      each answer in the relation of the claim the runtime needs some call that returns it, in any \
      order of the allocations, from every memory where the model has a call with these inputs and \
      this answer (Contract.includesOf_foreign_iff), and where other threads act some call for each \
      interleaving of the claim (Contract.includesOf_beside_iff); which answers the system gives is not modeled; \
      the last release of a task, a promise or an event-loop handle has no step in the source model, \
      except that of a finished task in Task.get and IO.wait, so the claim says nothing about a run with one)"

/-- **The runtimes of a claim of the counted route**: every runtime that has what the claim asks for
(`EndToEnd.RouteRuntime`). -/
structure CountedRuntime where
  /-- Whether the claim is about them with the rules of `lean_apply_n` (`EndToEnd.nestedRouteBase`). -/
  nested : Bool := false
  /-- Whether the claim asks for the contracts of the tables of standard externs. -/
  externs : Bool
  /-- The other contracts that the claim asks for, in words (`Answers.contractNames?`). -/
  asked : List String

/-- The runtime scope of a claim over the runtimes `runtime` without the application of closures: every runtime with the
layers of the inline-closure header that meets the contracts which this claim asks for. Of each call that a contract
admits the runtime has to have some outcome, and the runs of the claim are those of the runtime itself (with
`lean_apply_n` added in `closuresScope`). The answers of a
foreign call are those of a relation (`Source.Model.ForeignAnswers`). Which runs the claim covers depends on whether it is
about every relation, so the text on that is one of its own (`answersScope`), with what other threads can do in these
runs. -/
def CountedRuntime.plainScope (runtime : CountedRuntime) : String :=
  let contracts := runtime.asked ++ if runtime.externs then [tableContracts] else []
  "every runtime with the data layers of the generated main (EndToEnd.RouteRuntime)" ++
    if contracts.isEmpty then ", without any assumed contract" else
      s!" that has some outcome of each call in the assumed contracts of {", of ".intercalate contracts}"

/-- What a claim says of a run with a foreign call that it does not cover, and how the two runs agree. -/
private def answersAgree : String :=
  "and changes nothing else that Lean code reads, with the same answers in the Clight run, and it says \
    nothing about the other runs"

/-- The calls at which other threads act (`CallFamily.concurrent`), and what they can do there. -/
private def threadsAct : String :=
  "at a read or write of a reference, at a call on a promise, at one that waits for a task or reads its \
    state, and at one that starts a task, returns a promise or ends work of the event loop, other threads \
    can change shared counts, references, tasks and thunks, free shared objects and add new ones \
    (Source.Model.Change)"

/-- Which runs a claim with foreign calls covers, when it holds for every relation between these calls and
their answers. -/
def everyAnswersScope : String :=
  s!"; the claim holds for every relation between a foreign call and its answers: it covers the runs in \
    which each foreign call returns a value of its declared result type {answersAgree}; it holds for every \
    interleaving with other threads: {threadsAct}, with the same changes in the Clight run; a function that \
    reaches no such call has no step of another thread, and what a started task computes is no part of the \
    claim"

/-- Which runs a claim with foreign calls covers, when it is about one relation between these calls and their
answers (`Answers.fixed`). -/
def oneAnswersScope : String :=
  s!"; the claim is about one relation between the foreign calls and their answers: it covers the runs in \
    which each foreign call returns an answer of this relation {answersAgree}; it is about one set of \
    interleavings with other threads: {threadsAct} only as this set says"

/-- Whether the switch `switch` of a claim of the counted route, `externs` or `smallTags`, is on:
every term but `Externs.none` and `false`. -/
def switchOn (switch : Expr) : Bool :=
  let switch := switch.consumeMData
  !switch.isConstOf ``CertiLean.Source.Model.Externs.none && !switch.isConstOf ``Bool.false

/-- The domain of a claim at `smallTags = true` (`defaultArmDomains`), which the report prints under
the function. Its first words, `cases default arm`, are the fixed name by which a script counts
these functions. -/
def defaultArmDomain : String :=
  "cases default arm: tag < 2 ^ 32 (Primitives.smallTags): a `cases` with a default arm is taken \
    only on tags below 2^32; no inductive type has more constructors"

/-- Whether the term `e` names a constant with the switch `switch` (`binderIndex?`) and has it on. -/
def hasSwitch (env : Environment) (switch : Name) (e : Expr) : Bool :=
  (e.find? fun e =>
    (e.getAppFn.constName?.bind (binderIndex? env · switch)).any fun index =>
      e.getAppArgs[index]?.any switchOn).isSome

/-- The checked table routes store `smallTags` inside their file. The
literal `true` bounds default arms and `false` leaves them unrestricted.
Look up the constructor field by name so unrelated booleans in the file
cannot be misread as a condition on source tags. -/
private def checkedFileBoundsTags (env : Environment) (e : Expr) : Bool := Id.run do
  let some name := e.constName? | return false
  let some info := env.find? name | return false
  unless info.type.isAppOfArity `CertiLean.CompCert.V318.Concrete.Runtime.CheckedTable.File 1 do
    return false
  let file := unfoldNamed env e
  let ctor := `CertiLean.CompCert.V318.Concrete.Runtime.CheckedTable.File.mk
  unless file.isAppOf ctor do return false
  let some index := binderIndex? env ctor `smallTags | return false
  return file.getAppArgs[index]?.any (·.isConstOf ``Bool.true)

/-- Whether a claim restricts default arms to tags below `2 ^ 32`.
Read the explicit switch or the corresponding field of a checked file. -/
def boundsTags (env : Environment) (type : Expr) : Bool :=
  hasSwitch env `smallTags type || (type.find? (checkedFileBoundsTags env)).isSome

/-- The restriction on the default arms of the claims `claims` of a certified function:
`defaultArmDomain` when one of them bounds the tags (`boundsTags`), none otherwise. The source model
of such a claim has no step of a `cases` that reads a tag of `2 ^ 32` or more, so the claim says
nothing about a run that comes to one. -/
def defaultArmDomains (env : Environment) (claims : List Name) : Array String :=
  if claims.any fun claim => (env.find? claim).any fun info => boundsTags env info.type then
    #[defaultArmDomain]
  else #[]

/-- What the arguments `asked` and `externs` of a claim of the counted route say of its runtimes. None when a contract of
`asked` has no words. -/
def CountedRuntime.of? (asked externs : Expr) : Option CountedRuntime := do
  return { externs := switchOn externs, asked := (← Answers.contractNames? asked).map (·.replace "`" "") }

/-- **The runtimes of a claim of the counted route**, read from the runtime term `runtime` of its statement below the
quantifier over them (`Answers.opened`), a function of the ghost or of the entry world and heap:
`EndToEnd.headerRouteBaseAt asked externs program`, or this under `EndToEnd.nestedRouteBase`. None for every other
runtime. -/
partial def routeRuntime? (env : Environment) (runtime : Expr) : Option CountedRuntime := do
  let runtime := runtime.consumeMData
  if let .lam _ _ body _ := runtime then return ← routeRuntime? env body
  let head ← runtime.getAppFn.constName?
  let argument (name : Name) : Option Expr := do runtime.getAppArgs[← binderIndex? env head name]?
  match head with
  | ``CertiLean.EndToEnd.nestedRouteBase =>
    return { ← routeRuntime? env (← argument `base) with nested := true }
  | ``CertiLean.EndToEnd.headerRouteBaseAt => CountedRuntime.of? (← argument `asked) (← argument `externs)
  | _ => none

/-- Whether the runtime of a claim has the contracts of the foreign calls, so that its source runs can make
these calls: the statement `type` names the tables of standard externs (`Source.Model.Externs.tables`), a constant
with the switch `externs` that has it on, or a constant with a relation of answers. -/
def hasForeignCalls (env : Environment) (type : Expr) : Bool :=
  (type.find? (·.isConstOf ``CertiLean.Source.Model.Externs.tables)).isSome || hasSwitch env `externs type ||
    (type.find? fun e => (e.getAppFn.constName?.bind (binderIndex? env · `gives)).any fun index =>
      index < e.getAppNumArgs).isSome

/-- What the scope of a claim with foreign calls adds: which runs it covers. A claim about every relation of
answers covers the runs with any answers, and a claim about one relation (`fixed`, from `Answers.fixed`) only those
with its answers. Empty for a claim without these calls. -/
def answersScope (env : Environment) (type : Expr) (fixed : Bool) : String :=
  if !hasForeignCalls env type then "" else if fixed then oneAnswersScope else everyAnswersScope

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

/-- The runtime scope of a claim over the runtimes `runtime` for a module that applies closures
(`EndToEnd.HeaderRouteClosuresModuleCallRefines`): `plainScope` with the rules of `lean_apply_n`. An
application of the source model passes exactly the arguments that the closure misses, to a closure of
total arity at most 16, and requires `SharedClosureKept` of a shared one (`MatchedApplyClosure`), so
the claim is silent on every other run. -/
def CountedRuntime.closuresScope (runtime : CountedRuntime) : String :=
  s!"{runtime.plainScope} and with lean_apply_n, at every nesting depth of closure calls; silent \
    on a run that applies a closure to fewer or to more arguments than it still needs, one of more \
    than 16 arguments in all, one shared between threads with a single reference left, or one whose \
    function is in another C file"

/-- The runtime scope of a claim over the runtimes `runtime`. -/
def CountedRuntime.scope (runtime : CountedRuntime) : String :=
  if runtime.nested then runtime.closuresScope else runtime.plainScope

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
def contractBaseScope? (base : Expr) : Option String :=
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

/-- The runtime of the runtime map `runtime` of a claim: the term under its binders, as those of the entry world and
heap. -/
partial def mappedRuntime (runtime : Expr) : Expr :=
  match runtime with
  | .lam _ _ inner _ | .mdata _ inner => mappedRuntime inner
  | other => other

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
  let headOf (expr : Expr) : Name := expr.headBeta.consumeMData.getAppFn.constName?.getD .anonymous
  let contract := "EndToEnd.dispatcher with the assumed big-number contracts"
  let inner := mappedRuntime runtime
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
  let inner := mappedRuntime map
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

/-- Read one table of initializer names in execution order, including an empty table. The claim can
name the table (`unfoldNamed`), also as a definition for every relation of answers.
An unreadable table prevents classification. -/
def initializerTable? (env : Environment) (table : Expr) : Option (Array Name) := do
  let (_, units) ← (unfoldNamed env table).listLit?
  let cells ← units.toArray.mapM fun unit => do
    let unit := unit.consumeMData
    guard (unit.isAppOf ``CertiLean.CompCert.V318.Concrete.Runtime.CellUnit.mk)
    -- `CellUnit.cell` is the first field.
    let cell := (← unit.getAppArgs[0]?).consumeMData
    guard (cell.isAppOfArity ``Prod.mk 4)
    (cell.getArg! 2).consumeMData.name?
  return cells

/-- The direct constants (when present) followed by the once cells. Require both tables to
be readable before reporting a mixed claim. -/
def initializerCells? (env : Environment) (arguments : Array Expr) (mixed := false) :
    Option (Array Name) := do
  let first ← initializerTable? env (← arguments[7]?)
  guard !first.isEmpty
  if mixed then return first ++ (← initializerTable? env (← arguments[8]?))
  return first

/-- The scope of the claim of a simple ground declaration (`ToClight.GroundRefines`): the static
object graph of its global in the initial memory of the program, and every run of its body in the
closed source semantics of the recording over the modeled externs. -/
def groundRefinesScope : String :=
  "the initial memory of the program and every run of the body in the closed source semantics of \
    the recording"

end CertiLeanCertify

/-- The same entry digit table ties the caller to the runtime contracts. -/
def CertiLeanCertify.digitsScope : String :=
  ", for every runtime satisfying the data, layer and arithmetic contracts with the entry digit table"

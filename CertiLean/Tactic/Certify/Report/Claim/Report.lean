/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Report.Claim.Form

/-!
# The claims of one certified function

The theorem that the report names for a function, and its premises, scope and reached memories, from
`claimForm?`.
-/

public meta section

open Lean Elab Meta
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify

namespace CertiLeanCertify

/-- The primary C body can also have a refinement beside a computation theorem.
Check the program and function arguments of the generated statement. A fresh
recording for an alternate header may supply the declaration and code, but
a theorem about that alternate C program does not certify the selected one. -/
def bodyRefinement? (env : Environment) (ns : Name) (added : Array Name) : Option Name :=
  [`refines_program, `refines, `refines_counted].findSome? fun suffix => do
    let name := ns ++ suffix
    guard (added.contains name)
    let some (.thmInfo proof) := env.find? name | none
    let (head, args) := proof.type.getAppFnArgs
    let (program, fn, decl, code) ← match head, args with
      | ``CallRefines, #[p, f, d, c]
      | ``ModuleCallRefines, #[p, _, f, d, c]
      | ``HeaderRouteModuleCallRefines, #[_, p, _, f, d, c, _, _, _] => some (p, f, d, c)
      | _, _ => none
    guard (program.isConstOf (ns ++ `program) && fn.isConstOf (ns ++ `function))
    guard ([ns, ns ++ `again].any fun input =>
      decl.isConstOf (input ++ `declaration) && code.isConstOf (input ++ `code))
    return name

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

/-- The claim predicates with a hypothesis on runs of direct or once initializers. -/
def filledClaimHeads : List Name := initializedClaimHeads false

/-- The constants and once cells whose initializers run by the hypothesis of the theorem `claim`, in the order of
these runs, when it is a claim with that hypothesis (`filledClaimHeads`,
`initializerCells?`), empty for another one: the claim is for the terminating source runs of their
initializers, and certify does not show that they terminate. -/
def initializersRun (env : Environment) (claim : Name) : Array Name := Id.run do
  let some info := env.find? claim | return #[]
  let body := info.type.consumeMData.getForallBody.consumeMData
  unless filledClaimHeads.any body.isAppOf do return #[]
  return (initializerCells? env body.getAppArgs
    (body.isAppOf ``CertiLean.EndToEnd.FilledConstantRuns ||
      body.isAppOf ``CertiLean.EndToEnd.StaticConstantRuns)).getD #[]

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
  let paths := selected.modifyBase Name.getPrefix ++ `refines_layout_paths
  let filled := selected.modifyBase Name.getPrefix ++ `refines_initial_cells
  let statics := selected.modifyBase Name.getPrefix ++ `refines_initial_statics
  let free (claim : Name) := (claimReport env claim).1 == some #[]
  let ((premises?, _), reached?) := claimReportWithReached env selected
  -- The premises of `claim` are some of those of `selected`, and not all.
  let fewer (claim : Name) : Bool := match premises?, (claimReport env claim).1 with
    | some premises, some left => left.all premises.contains && left.size < premises.size
    | _, _ => false
  if generated.contains filled && !free selected && (free filled || fewer filled) &&
      fromFilledCells env filled then filled
  else if generated.contains statics && reached?.isSome && fewer statics then statics
  -- LayoutPaths contains the original call and proves the same layout
  -- and reached calls without spines. Both claims keep the same domains.
  else if generated.contains paths && reached? == some .layout && fewer paths &&
      (claimReportWithReached env paths).2 == some (.layout #["ParametersSpines entry"]) &&
      premises? == some #["ParametersSpines entry"] then paths
  else selected

/-- The name of the constant `name` of a local certificate when it is copied beside a linked one,
whose certificates are in the namespace `certified`: the claims `claims` go directly under
`certified.unlinked`, and what they use of the local certificate under `certified.unlinked.uses`.
A constant outside `certified` keeps its name. -/
def unlinkedName (certified : Name) (claims : List Name) (name : Name) : Name :=
  if !certified.isPrefixOf name then name else
    let scope := certified ++ `unlinked
    name.replacePrefix certified (if claims.contains name then scope else scope ++ `uses)

/-- The local claims kept beside the claims of a linked certificate (`unlinkedName`,
`adoptLinked`), among the theorems `generated`, in the order of their names. They are about the C
code of the function without the bodies of the linked functions. -/
def unlinkedClaims (certified : Name) (generated : Array Name) : List (String × Name) :=
  let kept := generated.filter (fun name => name.modifyBase Name.getPrefix == certified ++ `unlinked)
  (kept.qsort (·.toString < ·.toString)).toList.map ("unlinked", ·)

/-- The claims that the report of a certified function lists beside its principal claim `principal`,
each with its role, when the certification added them (`generated`); `certified` is the namespace of
the certificates and `refines` the principal claim of the decision.

* When `principal` is another theorem than `certified.refines`: `certified.refines`, the claim at
  any memory (`general`), and its claims from reached memories (`generalReached`) and from argument
  trees (`generalTrees`). The decision states them too, with other premises or at more memories.
* When the report puts `certified.refines` in the place of `refines` (`reportedClaim`): `refines`,
  the claim from the start of the program (`start`).
* The claim from the filled once cells (`initialCells`) and the one from the static objects of the
  program (`initialStatics`), when it is none of these.
* The claim at held heaps (`built`), with its own domain and premises. It is never selected
  as the principal claim by the counted retry.
* The sharing claim (`sharingGraph`) when callbacks preserve exact string and scalar-array data.
* The claim of the shape checker that the counted route states (`anyMemory`), whose premises are on the arguments:
  `certified.typed`, or `certified.refines_any_memory` when that is missing.
* The local claims that stay beside those of a linked certificate (`unlinkedClaims`). -/
def besideClaims (certified refines principal : Name) (generated : Array Name) :
    List (String × Name) :=
  let general := certified ++ `refines
  let reached := reachedNames general ++ [(general.appendAfter "_reached").appendAfter "_initial"]
  let generals := if principal == general then [] else
    [("general", general)] ++ reached.map ("generalReached", ·) ++
      (claimTrees? general generated).toList.map ("generalTrees", ·)
  let cells := certified ++ `refines_initial_cells
  -- The held claim stays beside the principal claim, with its own premises and domain.
  let narrower := if generated.contains (certified ++ `refines_placed) && principal == general
      then [("generalReached", certified ++ `refines_reached)] else []
  let shaped := certified ++ `refines_any_memory
  let typed := certified ++ `typed
  let anyMemory := if generated.contains shaped && generated.contains typed then typed else shaped
  let claims := generals ++ narrower ++ (if refines == principal then [] else [("start", refines)]) ++
    (if cells == refines then [] else [("initialCells", cells)]) ++
    [("initialCellsLP64", certified ++ `refines_initial_cells_lp64),
     ("graphLP64", certified ++ `refines_graph_lp64),
     ("streamMethods", certified ++ `over_stream_methods),
     ("wordCells", certified ++ `refines_word_cells),
     ("suppliedGraph", certified ++ `refines_supplied_graph),
     ("definedGraph", certified ++ `refines_defined_graph),
     ("persistentGraph", certified ++ `refines_persistent_graph),
     ("suppliedPersistentGraph", certified ++ `refines_supplied_persistent_graph),
     ("scheduledGraph", certified ++ `refines_scheduled_graph),
     ("suppliedScheduledGraph", certified ++ `refines_supplied_scheduled_graph),
     ("wordGraph", certified ++ `refines_word_graph),
     ("addressGraph", certified ++ `refines_address_graph),
     ("sharingGraph", certified ++ `refines_sharing_graph),
     ("importedGraph", certified ++ `refines_imported_graph),
     ("placed", certified ++ `refines_placed),
     ("directApplications", certified ++ `refines_direct),
     ("directBuiltApplications", certified ++ `refines_direct_built),
     ("initialStatics", certified ++ `refines_initial_statics),
     ("refines_fields", certified ++ `refines_fields),
     ("refines_tags", certified ++ `refines_tags),
     ("refines_tag", certified ++ `refines_tag),
     ("refines_numbers", certified ++ `refines_numbers),
     ("digits", certified ++ `refines_digits),
     ("refines_header", certified ++ `refines_header),
     ("refines_program", certified ++ `refines_program),
     ("refines_later", certified ++ `refines_later),
     ("refines_forwarded", certified ++ `refines_forwarded),
     ("refines_array_steps", certified ++ `refines_array_steps),
     ("refines_array_image", certified ++ `refines_array_image),
     ("built", certified ++ `refines_built), ("anyMemory", anyMemory), ("computes", certified ++ `computes)] ++
    countedNames.map (fun suffix => (suffix.toString, certified ++ suffix)) ++
    unlinkedClaims certified generated
  claims.filter fun (_, claim) => claim != principal && generated.contains claim

/-- The memories and arguments covered by a reported claim. A domain on a claim listed
beside the principal one applies only to that claim. -/
inductive ArgumentDomain where
  /-- For a function that takes a `Nat` or an `Int`. These memories hold no big number of a caller, or
  the statement passes none (`passesTagged`), so the claim is for the numbers that `lean.h` keeps in a
  boxed scalar on a 64-bit target (`LEAN_MAX_SMALL_NAT`, `LEAN_MIN_SMALL_INT`, `LEAN_MAX_SMALL_INT`). -/
  | reachedNumbers
  /-- For a function that takes a value of a type variable, a function value or a value of a type
  that is a field of another value or of an index, itself or in a field (`Takes.objects`). It can
  hold an array that the type of the argument does not show, as a list of arrays does at a type
  variable, and these memories hold none of a caller. -/
  | reachedValues
  /-- The same functions at a claim on constructor images (`ClaimMemories.image`), which hold no closure either. -/
  | imageValues
  /-- Caller objects, including arrays, under the per-kind conditions of `HeapHeld`. -/
  | builtMemories
  deriving BEq, Repr, Inhabited

/-- The name of the domain, the same in every report. The JSON report has the names of the domains of a
claim in the field `argumentDomains`, so a tally can count each. -/
def ArgumentDomain.name : ArgumentDomain → String
  | .reachedNumbers => "reachedNumbers"
  | .reachedValues => "reachedValues"
  | .imageValues => "imageValues"
  | .builtMemories => "builtMemories"

/-- What the domain says, for the plain report and the field `domains` of the JSON report. -/
def ArgumentDomain.text (domain : ArgumentDomain) : String :=
  s!"{domain.name}: " ++ match domain with
  | .builtMemories =>
      "HeapHeld need codes strings reserved allocation state memory, with the claim's premise " ++
      "on closed terms. Every object present in the source heap meets the per-kind relations " ++
      "and permissions of ObjectHeld. The heap may hold objects of every kind, tasks, promises " ++
      "and external objects among them, and of every count: persistent, drop-stopped, " ++
      "single-threaded or shared between threads (a negative m_rc, also -1). " ++
      s!"When drops are required, {DropsInitialClaim.releasedTieText}. " ++
      "The steps of a claim without drops are those of the calling thread too. " ++
      "Enabled array and string reads requiring m_other = 0 exclude linear headers " ++
      "(m_other = 0x80). Even persistent MPZ objects need freeable storage and a size word " ++
      "at offset -8, excluding compact read-only MPZ layouts. String writes with drops require " ++
      "capacity words even for persistent strings and writable areas for counted strings. " ++
      "Byte and binary64 reads require matching elements at their respective widths. " ++
      "This claim excludes byte writes. Payload correspondence can be " ++
      "partial. This is a heap condition, not a reachability proof."
  | .reachedNumbers =>
      "a Nat that the function takes is below 2^63 and an Int from -2^31 to 2^31 - 1 \
        (the claim covers no call with a big number)"
  | .reachedValues =>
      "a value of a type variable and a function value that the function takes hold no array, string, \
        thunk, task, mutable reference or big number, and neither does a value whose type is a field \
        of another value or of an index (the memories of the claim hold none of a caller)"
  | .imageValues =>
      "a value of a type variable that the function takes, and a value whose type is a field of another \
        value or of an index, is built from constructor objects, boxed scalars and numbers that fit into a \
        tagged word. No argument is or holds a closure, an array, a string, a thunk, a task, a mutable \
        reference or a big number (the claim places its arguments in the memory as such objects)"

/-- Whether the reached memories `memories?` of `claim` hold numbers of every size: they are those that keep the
blocks of the initial memory (`ReachedMemories.kept`), or the initialized source graphs. The established name
of the graphs is HeapGraph, so the statement distinguishes the proof from the inline claim over ordinary
graphs (`initializedGraph`). -/
def extendedMemories (env : Environment) (claim : Name) (memories? : Option ReachedMemories) : Bool :=
  memories?.any fun memory =>
    memory == .kept || memory.predicate == "HeapGraph.Extended" ||
    (memory.predicate == "HeapGraph" && (env.find? claim).any fun info =>
      let body := info.type.consumeMData.getForallBody.consumeMData
      body.getAppFn.constName?.any (initializedGraph · body.getAppArgs))

/-- Whether the statement of `claim` passes only tagged numbers for some argument (`isTaggedNumber`), as the claims
`f.certified.computes` of the call route do: at any memory, but for no big number. -/
def passesTagged (env : Environment) (claim : Name) : Bool :=
  (env.find? claim).any (passes ·.type)
where
  /-- Whether a variable that a statement begins with is of such a type. -/
  passes : Expr → Bool
    | .forallE _ domain body _ => isTaggedNumber domain || passes body
    | .mdata _ type => passes type
    | _ => false

/-- What the claim `claim` leaves out of the arguments of `function`, which takes `takes`: what its memories
(`claimMemories`) cannot hold and what its statement does not pass (`passesTagged`). -/
def domainsAt (function : Name) (takes : Takes) (claim : Name) : MetaM (Array ArgumentDomain) := do
  let env ← getEnv
  let memories := claimMemories env claim
  let memories? := memories.reached?
  let bounded := takes != .arrays && memories != .any
  -- HeapGraph.number allocates the big-number object at every integer.
  let extended := extendedMemories env claim memories?
  let numbers := passesTagged env claim || bounded && !extended && !memories?.any (·.predicate == "HeapGraph") &&
    (← Assumed.takes Assumed.numberTypes function) == .something
  return (if numbers then #[.reachedNumbers] else #[]) ++
    if bounded && !extended && takes matches .objects true then
      #[if memories == .image then .imageValues else .reachedValues] else #[]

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
  /-- What the function takes. The report reads every claim that it lists at these arguments. -/
  takes : Takes

/-- Whether the claim `claim` assumes that the calls of the closures that its module does not build
are runs, in any form (`closureRuns?`). The claims of the older closure routes state this without a
premise of that name, so the report has it only in the field `closuresRun`. -/
def assumesRuns (claim : Name) : MetaM Bool := do
  let some info := (← getEnv).find? claim | return false
  return (← closureRuns? info.type).any (·.arguments)

/-- Require the same supplier, slot, startup, code map and warm table.
The scheduled source includes the ordinary source at the same globals.
The larger callback premise is permitted only for exactly the same
closures, and remains explicit in the selected report. -/
private def scheduledReader (ns prior : Name) (generated : Array Name) (info : ConstantInfo) :
    MetaM Bool := do
  let env ← getEnv
  unless [`refines_supplied_graph, `refines_scheduled_graph, `persistent.scheduled].all
      (fun suffix => generated.contains (ns ++ suffix)) do return false
  let some (.thmInfo ordinary) := env.find? (ns ++ `refines_supplied_graph) | return false
  let some old := env.find? prior | return false
  let original := ordinary.type.getForallBody.consumeMData
  let actual := info.type.getForallBody.consumeMData
  unless ImportScope.scheduled actual && original.isApp && original.appFn! == actual.appFn! &&
      !ImportScope.scheduled original && (ImportScope.form? env ordinary.type).isSome &&
      (ImportScope.form? env info.type).isSome do return false
  let post := actual.appArg!
  let before := original.appArg!
  let nested := post.isAppOf ``PersistentRef.Scheduled.nestedGraphs
  let file := (if nested then post else post.getArg! 4).getArg! 1
  unless file.isConstOf (ns ++ `persistent.checkedFile) do return false
  let data := unfoldNamed env file
  let table := data.getArg! 4
  let cells := mkApp3 (mkConst ``CertiLean.CompCert.V318.Concrete.Runtime.BodyModule.cells)
    (table.getArg! 0) (table.getArg! 1) table
  if actual.getAppNumArgs == 19 then
    unless ← isDefEq cells (actual.getArg! 13) do return false
  else unless (table.getArg! 4).isAppOf ``List.nil do return false
  let earlier ← closureRuns? old.type
  let initial ← closureRuns? ordinary.type
  let later ← closureRuns? info.type
  if nested then
    unless before.isAppOfArity ``AfterCells.closureGraphs 16 &&
        before.getArg! 9 == post.getArg! 5 && before.getArg! 15 == data.getArg! 6 &&
        (← isDefEq (before.getArg! 8) (data.getArg! 2)) do return false
    let some calls := initial | return false
    return calls.hypotheses == #[``RouteForeignClosuresAt] && calls.arguments &&
      calls.built?.isSome && earlier == some calls &&
      later == some { calls with hypotheses := #[``PersistentRef.Scheduled.Callbacks] }
  unless before.isAppOfArity ``AfterCells.graphs 8 do return false
  let some source := (before.getArg! 4).find?
    (·.isAppOfArity ``CertiLean.Source.Model.routePrims 2) | return false
  let decls := mkApp2 (mkConst ``CertiLean.CompCert.V318.Concrete.Runtime.CheckedTable.File.declarations)
    (data.getArg! 0) file
  return earlier.isNone && initial.isNone && later.isNone && source.appArg! == data.getArg! 6 &&
    (← isDefEq (data.getArg! 2) (mkApp (mkConst ``CertiLean.GlobalInfo.ofDecls) decls))

/-- What the report states of the claim of the certified function `function` whose refinement
theorem is `refines`, among the theorems `generated` that the certification added. One rule holds
for every route: a claim without premises is reported as one only when its memories can hold what
the function takes (`takenBy`, `ClaimForm.covers`).

* When those of `refines` cannot and the certification has the claim `certified.refines` at any
  memory, the report puts that one first (`ReportedClaim.principal`) and lists `refines` beside it.
* The premises and the scope are those of the theorem that `claimTheorem` and `reportedTheorem` take
  for the claim put first. For a function that takes an array, a string, a thunk, a task or a
  mutable reference the counted placement claim can cover the argument. Otherwise it is
  the claim at any memory, and the reached claim is listed beside it.
* An additional counted claim takes precedence if it introduces no premise, covers the arguments
  without a new domain restriction, and removes a premise or the domain of the claim before it.
  On the same restricted domain it must remove a premise and introduce no stated assumption. A claim
  at every memory (`ClaimMemories.any`) also takes precedence over one that has premises at the memories
  that no call reaches (`ReachedMemories.others`): without a domain it covers every call that the other one
  covers. A claim on constructor images does not, since an image cannot hold every object. The earlier
  claims remain listed. The runs of the closures of other functions
  (`nestedClosuresPremise`) are no new premise beside a claim that assumes such runs in another form
  (`assumesRuns`).
* A stated assumption of the claim before (`claimAssumptions`) counts as a premise that an additional
  claim without one removes. When both have one, or neither has, assumptions decide nothing.
* The bound of a counted claim on the tags at a default arm (`defaultArmDomain`) is no restriction of
  the arguments here: no inductive type has a constructor above it. The report states it as a domain.
* When no claim is left whose memories can hold the arguments, the premise says so
  (`ClaimForm.withTaken`).

A claim at reached memories without big numbers or from the start of the program has the
domain `reachedNumbers` when the
function takes a `Nat` or an `Int`, and the domain `reachedValues` when the type of an argument does
not say what every part of it holds. It has none when the function takes an array or one of the other
objects that no reached memory holds: the claim is then the one at any memory. A claim on constructor
images has the domain `reachedNumbers` too, and `imageValues` in the place of `reachedValues`. A claim at any memory
whose statement passes only tagged numbers has the domain `reachedNumbers` too (`passesTagged`). -/
def reportedClaim (function refines : Name) (generated : Array Name) : MetaM ReportedClaim := do
  let env ← getEnv
  let certified := function ++ `certified
  let takes ← takenBy function
  -- A checked extension of the initial stores can cover constructor arguments
  -- even when the memory of the original claim alone cannot hold them.
  let later := refines.appendAfter "_reached"
  let extended := generated.contains later && (env.find? later).any fun info =>
    let type := Answers.opened info.type
    (type.isAppOf ``CertiLean.EndToEnd.AfterStores ||
      type.isAppOf ``CertiLean.EndToEnd.Closing.ReadStatics) &&
      (claimFormOf? env later info.type).any fun form => form.covers takes && form.premises.isEmpty
  let covers := extended ||
    ((env.find? refines).bind (claimFormOf? env refines ·.type)).all (·.covers takes)
  let general := certified ++ `refines
  let principal := if !covers && generated.contains general then general else refines
  let arrays := takes == .arrays
  -- The additional placement proof covers opaque arguments that the ordinary
  -- constructor and closure histories cannot hold. Keep the general theorem
  -- and the narrower reached proof in the report.
  let placed := certified ++ `refines_placed
  let selected := if arrays && principal == general && generated.contains placed &&
      (env.find? placed).any (fun info =>
        (Answers.opened info.type).isAppOfArity ``PlacedRuns 7 ||
        info.type.getForallBody.isAppOfArity ``ClosurePlacedRuns 8 ||
        info.type.getForallBody.isAppOfArity ``OwnedPlacedRuns 15) then placed
    else claimTheorem env principal (some generated) arrays
  let original := if arrays then selected else reportedTheorem env selected generated
  let domainsAt := domainsAt function takes
  -- Keep ties and incomparable claims beside the original. Dropping caller premises must
  -- not silently restrict which arguments a caller may supply.
  let mut reported := original
  let mut report := claimReportWithReached env original takes
  -- A reader can return a cached closure while accepting arbitrary caller objects.
  -- Keep that general claim primary if the new proof would restrict those objects.
  if original != selected && (env.find? original).any (fun info =>
      CountedRoute.builderGraphs.any ((Answers.opened info.type).isAppOf ·.1)) then
    let prior := claimReportWithReached env selected takes
    let domains ← domainsAt selected
    unless (← domainsAt original).all domains.contains do
      reported := selected
      report := prior
  -- A model of every contract answer can have an otherwise discharged claim.
  -- Prefer an independent counted proof only within the original argument domain.
  let older := fun name => (env.find? name).any fun info => olderRuntime env info.type
  -- A filled claim can cover arrays when it constructs the entire
  -- extended graph over the initialized heap.
  let variants := if arrays then `refines_initial_cells :: besideNames else besideNames
  for suffix in variants ++ [`refines_word_graph, `refines_word_cells,
      `refines_address_graph, `refines_supplied_scheduled_graph] do
    if arrays && suffix == `refines_counted_paths then continue
    let candidate := certified ++ suffix
    unless generated.contains candidate do continue
    let some form := (env.find? candidate).bind (claimFormOf? env candidate ·.type) | continue
    unless form.covers takes do continue
    let some before := report.1.1 | continue
    let next := claimReportWithReached env candidate takes
    let some after := next.1.1 | continue
    let assumed := claimAssumptions env [reported]
    let before := if !assumed.isEmpty && (claimAssumptions env [candidate]).isEmpty then
      before ++ assumed.map toString else before
    let added := after.filter (!before.contains ·)
    if suffix == `refines_initial_cells then
      let some nextInfo := env.find? candidate | continue
      unless evaluatedRun nextInfo.type &&
          form.reached?.any (·.everyKind) && extendedMemories env candidate form.reached? &&
          added.isEmpty && before.any (!after.contains ·) &&
          (claimAssumptions env [candidate]).all (assumed.contains ·) &&
          (← extendedGraphArguments function) do continue
      if let some calls ← closureRuns? nextInfo.type then
        let some prior := env.find? reported | continue
        unless (← closureRuns? prior.type) == some calls do continue
    let closures ← pure (added == #[nestedClosuresPremise]) <&&> assumesRuns reported
    if suffix == `refines_supplied_scheduled_graph then
      let some info := env.find? candidate | continue
      unless (added.isEmpty || added == #[ImportScope.scheduledPremise]) &&
          (claimAssumptions env [candidate]).all (assumed.contains ·) &&
          form.reached?.any (·.everyKind) && extendedMemories env candidate form.reached? &&
          (← extendedGraphArguments function) &&
          (← scheduledReader certified reported generated info) do continue
    else unless added.isEmpty || closures do continue
    let everywhere := form.memories == .any && report.2.any (!·.others.isEmpty)
    let replacesModel := added.isEmpty && older reported && !older candidate &&
      (claimAssumptions env [candidate]).all (assumed.contains ·)
    -- A checked target run can discharge the initializer hypothesis even
    -- when the reader has no other premises. Keep any portable claim.
    let word := suffix == `refines_word_graph || suffix == `refines_word_cells
    if word || suffix == `refines_address_graph then
      let some prior := env.find? reported | continue
      let some info := env.find? candidate | continue
      unless (claimAssumptions env [candidate]).all (assumed.contains ·) &&
          (← closureRuns? prior.type) == (← closureRuns? info.type) do continue
    let replay := word && !(initializersRun env reported).isEmpty
    unless replay || replacesModel || everywhere || before.any (!after.contains ·) ||
      !(← domainsAt reported).isEmpty do continue
    if [`refines_graph, `refines_word_graph, `refines_address_graph].contains suffix then
      let some info := env.find? candidate | continue
      let body := info.type.consumeMData.getForallBody.consumeMData
      if body.isAppOfArity ``CellPublication.Runs 16 then
        -- The concrete call must remove a premise without adding
        -- another assumption or dropping a callback.
        let some prior := env.find? reported | continue
        unless body.appArg!.isAppOfArity ``CellPublication.Returns 8 &&
            (claimAssumptions env [candidate]).all (assumed.contains ·) &&
            (← closureRuns? prior.type) == (← closureRuns? info.type) do continue
      if body.isAppOfArity ``LiveRoot.Runs 9 || body.isAppOfArity ``LiveRoot.Ordered 18 then
        -- Keep a claim about direct reference accesses supplemental. For
        -- a capture, require the same callbacks and no new assumptions.
        let some prior := env.find? reported | continue
        unless body.appFn!.appArg!.isConstOf ``Bool.false &&
            (claimAssumptions env [candidate]).all (assumed.contains ·) &&
            (← closureRuns? prior.type) == (← closureRuns? info.type) do continue
      -- Only the strengthened placement proof supplies opaque objects.
      if extendedMemories env candidate form.reached? then
        unless ← extendedGraphArguments function do continue
      else
        unless takes != .objects true && (← graphArguments function) do continue
    let domains ← domainsAt candidate
    unless domains.isEmpty do
      -- At the same restricted arguments, keep ties beside the original.
      unless before.any (!after.contains ·) && domains == (← domainsAt reported) &&
          (claimAssumptions env [candidate]).all (assumed.contains ·) do continue
    reported := candidate
    report := next
  let ((premises?, scope), memories?) := report
  let domains ← domainsAt reported
  let beside? := if selected != principal then some selected
    else (reachedNames principal).find? generated.contains
  return { principal, reported, beside?, premises?, scope, memories?, domains
           others := (besideClaims certified refines principal generated).filter
             (some ·.2 != beside?)
           takes }

/-- Retry caller premises, stated assumptions, placed readers and typed calls. The original claims
stay beside the independent proofs. -/
def retryConditional (function : Name) : TryCounted := fun before verdict => do
  let env ← getEnv
  let added := addedTheorems before env
  let startup := function ++ `certified.refines
  let original := if verdict.refines == startup.appendAfter "_caller" && added.contains startup then
      startup else verdict.refines
  -- Keep the additional claims requested before the extension of the stores.
  let claim ← reportedClaim function original
    (added.filter fun name => name != function ++ `certified.refines_initial_cells_reached &&
      name != function ++ `certified.refines_initial_closures_reached)
  -- A ground proof can discharge its own premises while the independently
  -- checked read proof still has callers for the counted route to cover.
  let read := verdict.fragment == "ground" && added.contains (startup.appendAfter "_reached")
  -- Proving publication from the initial memory leaves the independent
  -- counted reader useful at other caller memories, including object graphs.
  let chain := added.contains (startup.appendAfter "_published_chain")
  let model := (env.find? claim.reported).any fun info => olderRuntime env info.type
  -- The reached theorem can still restrict opaque arguments. In that case
  -- try to construct the whole argument graph before accepting the restriction.
  let restricted := added.contains (startup.appendAfter "_placed") &&
    claim.reported == startup.appendAfter "_reached" && claim.domains.contains .reachedValues
  return some (read || chain || model || restricted || claim.memories? == some .ownedPlaced ||
    claim.memories? == some .placed || claim.memories? == some .closurePlaced ||
    claim.premises?.any (!·.isEmpty) || !(claimAssumptions env [claim.reported]).isEmpty ||
    (added.contains claim.reported && (reachedSource? env claim.reported).isSome))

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

end CertiLeanCertify

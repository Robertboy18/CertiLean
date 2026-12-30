/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Report.Claim.Roles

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
  adapted declarations (`Recording.isCut`), item by item for a closure section, or on the header route, which certifies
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

public meta section

open Lean Elab Meta
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify
open CertiLean.Simulation.Concrete.Heap (ConstructorLayout)

namespace CertiLeanCertify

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
  /-- Each body occurs verbatim in the checked recording. Local callbacks whose addresses
  alone occur in the section retain their prototypes, without `LEAN_EXPORT`. -/
  | closureSection
  /-- The retained caller uses these local helpers through checked import signatures.
  Their bodies require separate proofs. The enclosing recording may omit initializers. -/
  | callerSection (cut : Bool) (providers : Array Name)
  /-- The same body and prototype checks after linking direct imports.
  `cut` records any omission of initializers by the enclosing bridge. -/
  | linkedSection (cut : Bool)
  deriving BEq, Repr

private def callerSectionName (cut : Bool) : String :=
  if cut then "caller-section-adapted" else "caller-section"

private def linkedSectionName (cut : Bool) : String :=
  if cut then "linked-closure-section-adapted" else "linked-closure-section"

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
      | some .closureSection => #["  bridge: closure-section (checked the retained bodies and \
          callback signatures against the emitter, leaving address-only callbacks as declarations)"]
      | some (.callerSection cut providers) =>
          #[s!"  bridge: {callerSectionName cut} (checked caller and prototypes{if cut then
            ", with closed-term chains omitted" else ""})",
            s!"  local calls requiring implementation proofs: {", ".intercalate (providers.toList.map toString)}"]
      | some (.linkedSection cut) => #[s!"  bridge: {linkedSectionName cut} \
          (checked the retained bodies and callback signatures after recompiling direct imports{if cut then
            ", with closed-term chains omitted from the enclosing file" else ""})"]
      | some (.linked cut) => #[linkedLine cut]
      | _ => #[])

/-- The fields of the JSON report of a function from the same data as `claimLines`:
`"claim": "unclassified"` when certify does not classify its claim, `premises` and `domains` when
they are not empty, and `bridge` for a header, an adapted file, a linked
file or a closure section. For a linked section, `linkedSectionName` records
any omission of initializers. A certified function without the field was compared with `emitCForDecls` exactly
(`BridgeComparison.exact`). -/
def claimFields (premises domains : Array String) (bridge? : Option BridgeComparison)
    (classified : Bool) : List (String × Json) :=
  (if classified then [] else [("claim", toJson "unclassified")]) ++
    (if premises.isEmpty then [] else [("premises", toJson premises)]) ++
    (if domains.isEmpty then [] else [("domains", toJson domains)]) ++
    (match bridge? with
      | some .adapted => [("bridge", toJson "adapted")]
      | some .closureSection => [("bridge", toJson "closure-section")]
      | some (.callerSection cut providers) =>
          [("bridge", toJson (callerSectionName cut)), ("localCalls", toJson (providers.map toString))]
      | some (.linkedSection cut) =>
          [("bridge", toJson (linkedSectionName cut))]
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

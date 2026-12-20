/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Assumption
import CertiLean.Tactic.Header.Domain
import CertiLeanCertify.Blockers
import CertiLeanCertify.Claim
import CertiLeanCertify.Controlled
import CertiLeanCertify.Extern
import CertiLeanCertify.Residual
import CertiLeanCertify.Statement
import CertiLeanCertify.TrustPolicy

/-!
# The rows of certify's report

Which constants of a module the report of `lake exe certify` lists (`isReported`), how it prints
names and texts (`printable` escapes the characters of `isUnprintable`, `nameText` quotes the
components that are not identifiers, `nameLt` orders the rows), and the row of one function:
`Entry` with its verdict and callees, its text line (`Entry.line`) and its JSON object
(`Entry.json`, with the step costs `StepCost.json` under `--timings`), the ground route's status
(`groundStatus`), the blockers with the ground fallback and the runtime exception marked
(`withGroundFallback`, `withRuntimeException`, `Entry.reportBlockers`), the auxiliaries without a
row of their own (`unreportedAuxiliaries`) and the text of an external function (`externText`).
These are definitions of the report only; no theorem is stated here.
-/

open Lean Elab
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify

namespace CertiLeanCertify

/-- A splitter realized for an imported matcher is not a function of this module. A splitter
that Lean compiles as a separate alias of a local matcher is: its recording has its own C
symbol, whether the matcher is public or private. -/
private def reportSplitter (env : Environment) (name : Name) (info : ConstantInfo) : Bool :=
  match name with
  | .str parent "splitter" => Id.run do
    let publicParent := privateToUserName parent
    unless Meta.isMatcherCore env parent || Meta.isMatcherCore env publicParent do return true
    let .defnInfo definition := info | return false
    let .const matcher _ := definition.value | return false
    return (matcher == parent || matcher == publicParent) && Meta.isMatcherCore env matcher &&
      env.constants.map₂.contains matcher && env.constants.map₂.contains name &&
      (Compiler.LCNF.impureExt.getState env).contains name
  | _ => true

/--
Whether `name` is a function of the module that the report lists, unless it is a constant that
the certification of a function generates (see `run`): a definition or an opaque constant that
is not a matcher, a splitter excluded by `reportSplitter`, an
auxiliary recursor or a `noConfusion` construction, and either has a name that is not
internal once its private prefix and macro scopes are erased, or has an impure LCNF
declaration in the module, so that its C code is in the module's C file, or has declaration
ranges, which Lean records for the declarations of the source and not for the constants that
elaboration generates: a private function
(a noncomputable one too), a function whose name starts with an underscore (one with
`@[implemented_by]` or a noncomputable one too), a function a macro
defines under a hygienic name and an initialization function, named or not, are listed, but not
the internal constants that elaboration adds without code, such as `f._sunfold` or the splitter
of a matcher of another module. A recognized constructor index is listed once, under its safe
name, with the recording root of the implementation. The origin decides, not the spelling.
-/
def isReported (env : Environment) (name : Name) (info : ConstantInfo) : Bool :=
    specName env name == name &&
    (!(privateToUserName name).eraseMacroScopes.isInternal ||
      ((Compiler.LCNF.impureExt.getState env).find? name).isSome ||
      (declRangeExt.find? env name).isSome || (ctorIdxImplementation? env name).isSome) &&
    !(Meta.isMatcherCore env name) && !isAuxRecursor env name && !isNoConfusion env name &&
    reportSplitter env name info &&
    match info with
    | .defnInfo _ | .opaqueInfo _ => true
    | _ => false

/--
Whether the report prints the character `c` escaped: a control character (C0, delete and C1), a
line or paragraph separator, a mark, embedding or isolate of the bidirectional algorithm, or the
byte order mark, any of which could make a name or a text look like other lines of the report.
-/
def isUnprintable (c : Char) : Bool :=
  c.val < 0x20 || (0x7f ≤ c.val && c.val < 0xa0) || c.val == 0x2028 || c.val == 0x2029 ||
    c.val == 0x200e || c.val == 0x200f || (0x202a ≤ c.val && c.val ≤ 0x202e) ||
    (0x2066 ≤ c.val && c.val ≤ 0x2069) || c.val == 0xfeff

/-- The character `c` as the report prints it: `\u{h}`, `h` its code point in hexadecimal, when
`isUnprintable c`, and `c` otherwise. -/
def charText (c : Char) : String :=
  if isUnprintable c then "\\u{" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "}" else c.toString

/-- The text `text` with each character escaped as `charText` does. -/
def printable (text : String) : String :=
  text.foldl (fun acc c => acc ++ charText c) ""

/-- Whether the name component `s` is an identifier: an identifier start followed by identifier
characters, none of which is `.`, `«`, `»` or a character that `isUnprintable` accepts. -/
def isPlainComponent (s : String) : Bool :=
  match s.toList with
  | c :: rest => isIdFirst c && rest.all isIdRest
  | [] => false

/--
The name `name` as the report prints it, different for different names: its components separated
by `.`, a number in decimal, a string as it is when `isPlainComponent` accepts it and otherwise
between `«` and `»`, with `\` and `»` preceded by `\` and the characters that `isUnprintable`
accepts written as `charText` does; the anonymous name as `[anonymous]`. `Name.toString` prints
the names with macro scopes, the inaccessible names and those whose first component starts with
`#` or `?` without `«»`, so that `«#a».b` and `«#a.b»` both print as `#a.b`.
-/
def nameText : Name → String
  | .anonymous => "[anonymous]"
  | name => ".".intercalate <| name.components.map fun
      | .num _ n => toString n
      | .str _ s =>
          if isPlainComponent s then s else
          "«" ++ s.foldl (fun acc c =>
            acc ++ if c == '\\' || c == '»' then "\\" ++ c.toString else charText c) "" ++ "»"
      | .anonymous => ""

/-- The order of the report: by `Name.toString`, and by `nameText` between names that print the
same. -/
def nameLt (left right : Name) : Bool :=
  left.toString < right.toString ||
    (left.toString == right.toString && nameText left < nameText right)

/-- What the ground route says of a function: its status and the sentence of the reason. -/
structure GroundStatus where
  /-- `checked`, `exists`, `failed` or `notRun`. -/
  status : String
  /-- The sentence of the reason that gives the status. -/
  reason : String

/--
What the ground route (`groundRejection`, run with the option `certified.ground`) says of the
function `name` with the verdict `verdict`, read off the sentence that it adds to the reason of
phase S: `checked` from `the ground route checks ...`, `exists` from `name.certified.ground exists:
...`, `failed` from `the ground route fails: ...`, each with that sentence up to the end of the
reason (the first of them in the reason when there are several); `certified` when the ground
route certifies the function (the fragment `groundConstantFragment`); and `notRun` when the reason
has none of them or another route certifies the function.
-/
def groundStatus (name : Name) (verdict : Verdict) : GroundStatus :=
  let notRun : GroundStatus := { status := "notRun", reason := "the ground route does not run on \
    the function: it runs in phase S on a simple ground declaration without [init] only" }
  match verdict with
  | .certified certified =>
      if certified.fragment == groundConstantFragment then
        { status := "certified", reason := s!"the ground route certifies {name} with \
            {certified.refines}: in the initial memory of the program, its global points to a \
            static object graph that represents the value that every run of its body in the \
            closed source semantics of the recording returns" }
      else notRun
  | .rejected rejection =>
      let sentences := [("exists", s!"{name ++ `certified ++ `ground} exists: "),
        ("checked", "the ground route checks "), ("failed", "the ground route fails: ")]
      let found := sentences.filterMap fun (status, start) =>
        match rejection.reason.splitOn ("; " ++ start) with
        | before :: rest@(_ :: _) =>
            some (before.length, { status, reason := start ++ ("; " ++ start).intercalate rest })
        | _ => none
      match found.foldl (init := none) fun first? next =>
          match first? with
          | some first => if next.1 < first.1 then some next else first?
          | none => some next with
      | some (_, ground) => ground
      | none => notRun

/-- The verdict of one function, with its name and the functions its code calls. -/
structure Entry where
  name : Name
  /-- The physical recording root when the compiler implements this safe definition separately. -/
  implementation? : Option Name := none
  verdict : Verdict
  /-- The external C functions the code calls, as `symbol (declaration)`, except those of
  `tableBodies`, `natCompareBodies` and `ofNatBodies`, then the external functions that the
  bodies of `natCompareBodies` call (`natCompareExterns`) and those that the bodies of
  `ofNatBodies` call (`ofNatExterns`), then the functions of `lean.h` the C of its
  function section calls, as `symbol (lean.h)` (`headerCallsOf`), with the cold paths such as
  `lean_obj_once_cold` in place of `onceBodies` (`HeaderCalls.onceDependencies`). -/
  externs : Array String
  /-- The functions of `lean.h` that only the module initializer for the function calls, as
  `symbol (lean.h)`, those of `externs` left out (`headerCallsOf`). -/
  initializerExterns : Array String := #[]
  /-- The functions with `@[extern]` that the code calls whose symbols are functions of `lean.h`
  that the lowered C file defines by their table body (`HeaderCalls.tableBodies`), as
  `symbol (declaration)`, and for a function with `@[extern]`, its symbol when it is one of
  `tableSymbols`, whose body each lowered unit that calls it defines; `externs` leaves them out. -/
  tableBodies : Array String := #[]
  /-- The functions with `@[extern]` that the code calls whose symbols are `dec` wrappers of the
  `Nat` comparisons that the lowered C file defines by their bodies
  (`HeaderCalls.natCompareBodies`), as `symbol (declaration)`; `externs` leaves them out and
  lists the functions their bodies call (`natCompareExterns`). -/
  natCompareBodies : Array String := #[]
  /-- The functions with `@[extern]` that the code calls whose symbols are the `ofNat` and `ofInt`
  conversions of `lean.h` (`lean_uint8_of_nat` to `lean_usize_of_nat`, `lean_int8_of_nat` to
  `lean_isize_of_nat` and `lean_int8_of_int` to `lean_isize_of_int`), `lean_nat_to_int` or the
  `Int` arithmetic (`lean_int_neg`, `lean_int_add`, `lean_int_sub`, `lean_int_mul`) that the
  lowered C file defines by their bodies (`HeaderCalls.ofNatBodies`), as `symbol (declaration)`;
  `externs` leaves them out and lists the functions their bodies call (`ofNatExterns`). -/
  ofNatBodies : Array String := #[]
  /-- The functions of `lean.h` that the C of the function calls and that the lowered C file
  defines as internal helpers for the once cells of the unit (`HeaderCalls.onceBodies`,
  `ToClight.onceDefinitions`), as `symbol (lean.h)`: `lean_obj_once`, `lean_uint8_once` to
  `lean_usize_once`, `lean_float32_once` and `lean_float_once`; `externs` leaves them out and
  lists the functions their bodies call on the cold path, such as `lean_obj_once_cold`
  (`HeaderCalls.onceDependencies`). -/
  onceBodies : Array String := #[]
  /-- The functions of `externs` that only the cold paths of `onceBodies` call
  (`HeaderCalls.onceDependencies`), such as `lean_obj_once_cold`, as `symbol (lean.h)`. -/
  coldPathExterns : Array String := #[]
  /-- Why the transparent emitter does not print the C of the function, when it does not: the
  functions of `lean.h` it calls are not listed. -/
  unlisted? : Option String := none
  /-- The functions of other modules the code calls that are not external. -/
  others : Array Name
  /-- The functions of other modules that certify linked into the C file of the function before
  it certified it (`linkedVerdict`): the certificate is about that C file with their bodies. -/
  linked : Array Name := #[]
  /-- The `@[csimp]` theorems of the module whose entries certify's compilation applied where it
  compiled the function (`ControlledCompilation.csimp`). -/
  csimp : Array Name := #[]
  /-- What the ground route says of the function, with `--ground` (`groundStatus`). -/
  ground? : Option GroundStatus := none
  /-- The premises of the claim of a certified function (`claimPremises`), none for a function
  that is not certified; the JSON report has them only when there are any. -/
  premises : Array String := #[]
  /-- The stated assumptions (`@[certilean_assumption]`, `Assumption.assumptionsIn`) that occur in
  the claims of a certified function (every claim the report lists and every theorem that its
  certification generated, the claims grafted from a second decision included), directly or inside
  the definitions that they name, none for a function that is not certified: hypotheses of its
  theorems for which no general proof exists yet. The plain report prints each as a line
  `  assumption: ...` and the JSON report has them in the field `assumptions` when there are any. -/
  assumptions : Array Name := #[]
  /-- The domains of the source steps of the externs that the code of a certified function calls
  (`Tactic.Header.stepDomains`), none for a function that is not certified: the source model has
  no step of the extern outside its domain, so the claim says nothing about the runs that call it
  there, such as the premise `n.toNat < smallNatBound lean64` of `USize.toNat`. They
  are not premises of the claim's statement; the plain report prints each as a line
  `  domain: ...` under the function, and the JSON report has them in the field `domains` when
  there are any. -/
  domains : Array String := #[]
  /-- How the C text of a certified function was compared with Lean's emitter
  (`BridgeComparison.ofVerdict?`), none for a function that is not certified: `exact` with
  `emitCForDecls`; `adapted` when the bridge phase compared its recording with Lean's emitter on
  its sections alone, with the declarations of the closed terms whose chains it leaves out adapted
  (`Recording.isCut`, `declareCut (emitSection ...)`), so that its C text is that of an adapted
  file, not of the module's C file; `header` for a function of the header route, which certifies
  the lean.h body of its header row before the record and bridge phases (`headerVerdict?`);
  `linked cut` for a function whose C file has the bodies of functions of other modules that
  certify linked into it (`linked`), so that its C text is that of a constructed file. The plain
  report prints the line `  bridge: adapted (...)` under an adapted function and
  `  bridge: linked (...)` under a linked one, and the JSON report has the field
  `"bridge": "adapted"`, `"bridge": "header"`, `"bridge": "linked"` or
  `"bridge": "linked-adapted"`; a certified function without the field was compared with
  `emitCForDecls` exactly. -/
  bridge? : Option BridgeComparison := none
  /-- Whether certify classifies the statement of the claim of a certified function
  (`claimForm?`): when it does not, `premises` is empty although the statement may have premises,
  and the report says that the claim is unclassified (`claimLines`, `claimFields`). -/
  classified : Bool := true
  /-- The runtime scope of the claim of a certified function (`claimScope`), empty for a function
  that is not certified; the JSON report has it in the field `level1Scope`. -/
  level1Scope : String := ""
  /-- The reached memories of the claim of a certified function and its premises at any other
  memory (`claimReached?`), none for a claim that is not from the reached memories: the plain
  report prints them as the lines `  reached: ...` and `  other memories: ...` (`reachedLines`),
  the JSON report as the fields `reachedScope` and `otherMemoryPremises` (`reachedFields`). -/
  reachedMemories? : Option ReachedMemories := none
  /-- The claim from the memories reached from the initial memory of a certified function, named
  after its source claim `n` as `n_reached` (`claimTheorem`), when its certification generated one
  (`generatedNames`); none otherwise.
  The plain report names it after the source claim and the JSON report lists it in the field
  `theorems`. -/
  reached? : Option Name := none
  /-- Total correctness at the dispatcher from one shared initialized memory. -/
  warmTotal? : Option Name := none
  /-- The cold claim of a certified function of the once route, `f.certified.refines_cold`, with the
  last component of the name of its head and the premises of its statement (`claimCold?`), none
  otherwise; the JSON report has the theorem and the premises in the field `coldClaim`. -/
  coldClaim? : Option (Name × String × Array String) := none
  /-- The claim from the initial memory of the program of a certified function of the once route,
  `f.certified.refines_initial`, with the premises of its statement (`claimOnceInitial?`), none
  otherwise; the JSON report has it in the field `initialClaim`. -/
  initialClaim? : Option (Name × Array String) := none
  /-- The claim from the initial memory of the program of a certified function with a reached
  claim at an entry with scalar parameters, `f.certified.refines_reached_initial`, with the premises
  and the scope of its statement (`claimReachedInitial?`), reported beside the reached claim
  `reached?`, whose corollary at the initial memory it is; none otherwise. The plain report
  prints it as the lines `  initial-memory claim: ...` and `    initial-memory premise: ...`,
  the JSON report has it in the field `reachedInitialClaim`. -/
  reachedInitial? : Option (Name × Array String × String) := none
  /-- With `--blockers`, the JSON of the blockers of the module route (`Blockers.blockersJson`). -/
  blockers? : Option Json := none
  /-- The header row of a function certified by the header route (fragment `header`,
  `headerRoute?`): its C function, its theorem, and whether its statement has the premise
  `System.Platform.numBits = 64` (`hasPlatformPremise`), and whether it is a level-(3) row
  (`@[header_total]`, `totalRowOf?`), whose theorem is the certificate total; none otherwise. -/
  headerRow? : Option (String × Name × Bool × Bool) := none
  statements? : Option (Array Json) := none
  /-- The layouts of the claimed locals of the claim of a certified function of the covered route
  with reset blocks (`claimLayouts`), empty otherwise; the plain report prints them under the
  function (`layoutLines`) and the JSON report has them in the field `layouts`
  (`layoutFields`). -/
  layouts : Array (Name × List CertiLean.Simulation.Concrete.Heap.ConstructorLayout) := #[]
  /-- The layouts of the parameters of a certified function whose claim places its arguments by a
  heap image (`imageClaim`, `parameterLayouts`), empty otherwise; the plain report prints them
  under the function (`parameterLines`) and the JSON report has them in the field
  `parameterLayouts` (`parameterFields`). -/
  parameterLayouts :
    Array (Name × List CertiLean.Simulation.Concrete.Heap.ConstructorLayout) := #[]

/-- The blockers `blockers` of the function `name` with the verdict `verdict`, and after them, when
the claim of the ground route falls back to `EndToEnd.GroundCallRefines`,
`EndToEnd.StaticCallRefines` or `EndToEnd.StaticCallRefinesAt`
(`Certified.groundFallback?`), one more of the class `groundInitial` whose node is the error of the
claim at the initial memory of the program, so that no fallback is silent. -/
def withGroundFallback (name : Name) (verdict : Verdict) (blockers : Json) : Json :=
  match verdict with
  | .certified { groundFallback? := some reason, .. } =>
      let fallback := Json.mkObj [("body", toString name), ("class", "groundInitial"),
        ("node", reason)]
      match blockers with
      | .arr items => .arr (items.push fallback)
      | _ => .arr #[fallback]
  | _ => blockers

/-- The phase of a function whose decision raised a runtime exception (`runtimeException?`). -/
def runtimePhase : String := "X (runtime exception)"

/-- The first words of the reason of `runtimeRejection name`. -/
def runtimeReasonHead (name : Name) : String :=
  s!"certify reached a limit of Lean while it decided {name}, a runtime exception, which it \
    catches for each function, so that the module's other functions keep their verdicts: "

/-- The rejection of the function `name` whose decision (`decideFunction`) raised the runtime
exception `message` (a `maxRecDepth` exception would otherwise end the run and lose the report of
the module): not certified in the phase `runtimePhase`, with `message` in its reason. -/
def runtimeRejection (name : Name) (message : String) : Rejection :=
  { phase := runtimePhase, reason := runtimeReasonHead name ++ message }

/-- The blockers `blockers` of the function `name` with the verdict `verdict`, and after them, when
its decision raised a runtime exception (`runtimeRejection`), one more of the class
`runtimeException` whose node is the first line of the exception's message, so that the report
of blockers names it. -/
def withRuntimeException (name : Name) (verdict : Verdict) (blockers : Json) : Json :=
  match verdict with
  | .rejected { phase, reason, .. } =>
      match (reason.dropPrefix? (runtimeReasonHead name)).map (·.toString) with
      | some message =>
          if phase != runtimePhase then blockers else
          let item := Json.mkObj [("body", toString name), ("class", "runtimeException"),
            ("node", (message.splitOn "\n").headD message)]
          match blockers with
          | .arr items => .arr (items.push item)
          | _ => .arr #[item]
      | none => blockers
  | _ => blockers

/-- Decorate the blockers of the emitted implementation with the safe entry's verdict. -/
def Entry.reportBlockers (entry : Entry) (scope : Blockers.Scope) : Json :=
  withRuntimeException entry.name entry.verdict (withGroundFallback entry.name entry.verdict
    (Blockers.blockersJson (Blockers.blockers? scope (entry.implementation?.getD entry.name))))

/-- A recognized implementation already has a report row under its safe name. -/
def unreportedAuxiliaries (env : Environment) (scope : Blockers.Scope) (functions : Array Name) : Array Name :=
  Blockers.auxiliaryNames scope.declarations (functions ++ functions.filterMap (ctorIdxImplementation? env))

/--
One line of the plain report: the names as `nameText` prints them (the total once when it is the
principal certificate, kind `total`), the reason on one line with the
characters that `isUnprintable` accepts escaped (`printable`), the first line of the error of a
failed attempt at the return theorem (`Certified.returnsReason?`, so that no failure is silent),
and, after the `@[csimp]` theorems of the module active while the function was compiled, when
there are some.
-/
def Entry.line (entry : Entry) : String :=
  let headerText : Option (String × Name × Bool × Bool) → String
    | some (symbol, row, platform, total) =>
        let premise := if platform then
          "; under System.Platform.numBits = 64, for 64-bit targets only" else ""
        let certificate := if total then
            "total by the level-(3) header row, arguments and result represented by relations,"
          else "computes by the header row"
        s!"; certificate {certificate} {nameText row}; \
          trusted: {headerTrusted symbol}{premise}"
    | none => ""
  let csimp := if entry.csimp.isEmpty then "" else
    s!" (compiled under @[csimp] {", ".intercalate (entry.csimp.toList.map nameText)})"
  let name := nameText entry.name
  let linked := if entry.linked.isEmpty then "" else
    s!" (with the linked functions of other modules {", ".intercalate (entry.linked.toList.map nameText)})"
  match entry.verdict with
  | .certified certified =>
      let returnsAtCalls := match certified.returnsAtCalls? with
        | some returnsAtCalls => s!", {nameText returnsAtCalls}"
        | none => ""
      -- a failed attempt at `f.certified.returns` (or `f.certified.returnsAtCalls`), its first line
      let failure := match certified.returnsReason? with
        | some reason =>
          let first := ((reason.splitOn "\n").headD "").trimAscii.toString
          s!" (return theorem failed: {printable first})"
        | none => ""
      s!"certified {name}: {nameText certified.refines}\
        {match entry.reached? with | some reached => s!", {nameText reached}" | none => ""}\
        {match certified.returns? with | some returns => s!", {nameText returns}" | none => ""}\
        {match certified.total? with
          | some total => if total == certified.refines then "" else s!", {nameText total}"
          | none => ""}\
        {match certified.totalScope? with | some scope => s!" [{scope.text}]" | none => ""}\
        {match entry.warmTotal? with
          | some warm => s!", {nameText warm} [initialized memory, tagged arithmetic]"
          | none => ""}\
        {returnsAtCalls} \
        (fragment {certified.fragment}{headerText entry.headerRow?}){failure}{csimp}{linked}"
  | .rejected rejection =>
      match (rejection.reason.splitOn "\n").map (printable ·.trimAscii.toString) with
      | [] => s!"not certified {name}: {rejection.phase}{csimp}"
      | first :: rest =>
          s!"not certified {name}: {rejection.phase}: {first}\
            {if rest.isEmpty then "" else " " ++ "; ".intercalate rest}{csimp}"

/-- The JSON of the cost of a step; heartbeats in thousands. -/
def _root_.CertiLean.Tactic.Certify.StepCost.json (cost : StepCost) : Json :=
  Json.mkObj [("step", cost.step), ("milliseconds", cost.milliseconds),
    ("heartbeats", cost.heartbeats), ("kernelMilliseconds", cost.kernel.milliseconds),
    ("kernelHeartbeats", cost.kernel.heartbeats), ("size", cost.size)]

/-- The JSON of one function, with the costs of its steps when `timings`. -/
def Entry.json (timings : Bool) (entry : Entry) : Json :=
  let calls : List (String × Json) :=
    (entry.statements?.toList.flatMap fun rows =>
      [("statements", Json.arr rows)] ++
      (entry.reached?.map fun reached => ("reachedTheorem", Json.mkObj
        [("nameComponents", nameComponents reached), ("name", toJson reached.toString)])).toList) ++
    [("externs", toJson entry.externs),
    ("initializerExterns", toJson entry.initializerExterns),
    ("tableBodies", toJson entry.tableBodies)] ++
    (if entry.natCompareBodies.isEmpty then []
      else [("natCompareBodies", toJson entry.natCompareBodies)]) ++
    (if entry.ofNatBodies.isEmpty then []
      else [("ofNatBodies", toJson entry.ofNatBodies)]) ++
    (if entry.onceBodies.isEmpty then []
      else [("onceBodies", toJson entry.onceBodies),
        ("coldPathExterns", toJson entry.coldPathExterns)]) ++
    [("otherModuleCalls", toJson (entry.others.map toString))] ++
    (if entry.linked.isEmpty then []
      else [("linkedCallees", toJson (entry.linked.map toString))]) ++
    [
    ("csimp", toJson (entry.csimp.map toString))] ++
    (entry.implementation?.map fun code => ("implementationNameComponents", nameComponents code)).toList ++
    claimFields entry.premises entry.domains entry.bridge? entry.classified ++
    (if entry.assumptions.isEmpty then []
      else [("assumptions", toJson (entry.assumptions.map toString))]) ++
    layoutFields entry.layouts ++ parameterFields entry.parameterLayouts ++
    (entry.warmTotal?.map fun warm => ("warmTotal", toJson warm.toString)).toList ++
    (entry.coldClaim?.map fun (cold, _, premises) => ("coldClaim",
      Json.mkObj [("theorem", toJson cold.toString), ("premises", toJson premises)])).toList ++
    (entry.initialClaim?.map fun (initial, premises) => ("initialClaim",
      Json.mkObj [("theorem", toJson initial.toString), ("premises", toJson premises)])).toList ++
    (entry.reachedInitial?.map fun (initial, premises, scope) => ("reachedInitialClaim",
      Json.mkObj [("theorem", toJson initial.toString), ("premises", toJson premises),
        ("scope", toJson scope)])).toList ++
    (entry.unlisted?.map fun reason => ("headerCallsUnlisted", toJson reason)).toList ++
    (entry.ground?.map fun ground => ("ground", Json.mkObj [("status", ground.status),
      ("reason", ground.reason)])).toList ++
    (entry.blockers?.map fun blockers => ("blockers", blockers)).toList
  match entry.verdict with
  | .certified certified =>
      let costs : List (String × Json) := if timings then
          [("nodes", certified.nodes),
            ("costs", Json.arr ((#[StepCost.total certified.costs] ++ certified.costs).map
              StepCost.json))]
        else []
      let fields : List (String × Json) := [("name", toString entry.name),
        ("nameComponents", nameComponents entry.name), ("status", "certified"),
        ("fragment", certified.fragment),
        ("level1Scope", entry.level1Scope),
        ("theorems", toJson ((#[certified.refines] ++ entry.reached?.toArray ++
          certified.returns?.toArray ++ certified.returnsAtCalls?.toArray).map toString)),
        ("total", toJson (certified.total?.map toString)),
        ("level3Scope", (certified.totalScope?.map TotalScope.toJson).getD Json.null),
        ("totalReason", toJson certified.totalReason?),
        ("returnsValue", toJson (certified.returnsValue?.map toString))]
      Json.mkObj <| fields ++
        (certified.returnsReason?.map fun reason => ("returnsReason", toJson reason)).toList ++
        reachedFields entry.reachedMemories? ++
        [("axioms", toJson (certified.axioms.map toString))] ++
        (if certified.kind == .refines then []
          else [("certificate", toJson certified.kind.text)]) ++
        (entry.headerRow?.map fun (symbol, row, platform, total) => ("headerRow", Json.mkObj
          ([("symbol", toJson symbol), ("theorem", toJson row.toString),
            ("platformPremise", toJson platform)] ++
            (if total then [("total", toJson true)] else []) ++ [
            ("trusted", toJson (headerTrusted symbol))]))).toList ++
        costs ++ calls
  | .rejected rejection =>
      let costs : List (String × Json) := if timings && !rejection.costs.isEmpty then
          [("nodes", rejection.nodes),
            ("costs", Json.arr ((#[StepCost.total rejection.costs] ++ rejection.costs).map
              StepCost.json))]
        else []
      let residual : List (String × Json) := match rejection.residual? with
        | some residual =>
            [("residual", Json.mkObj [("name", toString residual.name),
              ("statement", residual.statement), ("witness", residual.witness),
              ("holes", toJson residual.holes)])]
        | none => []
      Json.mkObj <| ([("name", toString entry.name), ("nameComponents", nameComponents entry.name),
        ("status", "not certified"),
        ("phase", rejection.phase), ("reason", rejection.reason)] : List (String × Json)) ++
        residual ++ costs ++ calls

/-- An external function as the report prints it: its C symbol and its declaration. -/
def externText : Name × Option String → String
  | (name, some symbol) => s!"{printable symbol} ({nameText name})"
  | (name, none) => s!"inline C ({nameText name})"

end CertiLeanCertify

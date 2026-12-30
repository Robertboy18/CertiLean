/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Report.Claim.Streams
public import CertiLean.Tactic.Certify.Report.Claim.Table
public import CertiLean.Tactic.Certify.Debug.HeaderFile
public import CertiLean.Tactic.Certify.Debug.PrintReached

/-!
# Recognizing debug continuation certificates

The wrapper constructs its callers' graphs. The runtime can record a
host request, while the applied closure code uses the ordinary counted
obligation for silent runs. A trace through stderr additionally requires the
checked output file, its preserved declarations and its stream methods.
-/

public meta section

namespace CertiLeanCertify.DebugClaim

open Lean
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify

/-- Every application, including the one made by the host wrapper, has a
counted call of actual code in the containing program. -/
def callbacks : String :=
  "ArgumentClosuresRun calls (RouteForeignClosures at every depth, with no exempt names. Each \
    matched closure call runs a function of the containing C program silently, returns an \
    object, preserves the caller's locals, counts and heap invariants.)"

/-- The host boundary distinguishes a request from the silent direct
application and records the argument supplied to the runtime. -/
def scope : String :=
  "Debug.model constructs a memory for every finite HeapGraph.Extended from the empty \
    initial world of this file and every containing program that retains its enabled debug \
    prototypes. The standard data and extern tables use their counted contracts. A returning \
    host request, print_backtrace(false) or sleep_for(milliseconds(ms)), has a visible event \
    and leaves the modeled Lean heap alone before lean_apply_1 calls the supplied thunk on \
    boxed unit. The wrapper result is existential in traces. It specifies neither bytes \
    printed nor elapsed time. Applications supply exactly the missing arguments up to arity \
    16, with SharedClosureKept for shared closures. The claim covers terminating typed source \
    runs with related, cast arguments" ++ everyAnswersScope

/-- In a file with a checked forwarding thunk the proof discharges the
callback premise for every typed sleep call of that file. -/
def localThunk : String :=
  "In the emitted file ThunkRuns.clight uses the verified local closure and its direct \
    callee. It needs no supplied callback proof. For every UInt32 duration and every object in \
    the world slot the source allocates the closure, passes the original milliseconds, releases \
    the exclusive closure and returns boxed unit. The C call takes the single integer argument \
    and returns boxed unit. In the additional result for arbitrary \
    callbacks or larger programs the following condition applies. " ++ callbacks ++ " "

/-- A trace can call into a redirected stream. Both modules must agree
on the common program, code addresses and counted heap configuration. -/
def linkedStderr : String :=
  "Debug.Print.Stderr and Debug.Print.Link (the checked lean_io_eprintln export with the \
    same route requirements, one containing program with initial memory, shared code \
    pointers, and preserved debug and stream getter declarations)"

/-- The stream method can itself call closures at a chosen finite depth. -/
def methods : String :=
  "ArgumentClosuresRun stream methods (CheckedTable.File.Callbacks for every matched \
    method call at the chosen finite depth, with no exempt names)"

/-- The assertion and drop are part of the returning-call contract. -/
def printScope : String :=
  "For every caller HeapGraph.Extended and each fixed live stream binding, \
    Debug.Print.model records the incoming message pointer and runs the linked \
    lean_io_eprintln implementation. Only returning calls with IO.ok on unit are covered. \
    It checks the zero tag, drops that result with lean_dec, then applies the continuation \
    to boxed unit. The stream can be redirected. The root result is existential in traces \
    and specifies no device output. The conversion, continuation and stream methods \
    require counted runs in the linked program. The claim covers terminating typed source \
    runs with related, cast arguments" ++ everyAnswersScope

/-- Require both members of the counted callback proof in their actual
order. A proof of the caller alone does not identify these two inputs. -/
private def callbackMembers (env : Environment) (ns : Name) (outer inner : Expr) : Option Unit := do
  let sub := ns ++ `callback
  guard (outer.isConstOf (sub ++ `input) && outer != inner)
  guard ((inner.constName?.bind env.find?).any (·.type.isConstOf ``Closing.Input))
  let proof ← env.find? (sub ++ `refines)
  let body := proof.type.consumeMData
  guard (body.isAppOfArity ``HeaderRouteModuleCallRefines 9)
  let members := body.getArg! 2
  guard (members.isAppOfArity ``List.map 4 && (members.getArg! 2).isConstOf ``Closing.Input.declaration)
  let (_, inputs) ← members.appArg!.listLit?
  guard (inputs == [outer, inner])

/-- The timer must be a member of this same file. Check both named
continuations against their kernel proof and decode every header family. -/
private def timerScope? (env : Environment) (input file code : Expr) : Option String := do
  let some name := input.constName? | none
  let ns := name.modifyBase Name.getPrefix
  guard (code.isConstOf (ns ++ `sleepCode))
  let data := unfoldNamed env code
  guard (data.isAppOfArity ``Debug.Header.SleepCode.mk 4)
  let (_, members) ← ((unfoldNamed env file).getArg! 1).listLit?
  guard (members.contains (data.getArg! 0))
  callbackMembers env ns (data.getArg! 1) (data.getArg! 2)
  let names ← Answers.contractNames? data.appArg!
  let contracts := if names.isEmpty then "" else
    " The header map uses " ++ String.intercalate ", " (names.map (·.replace "`" "")) ++ "."
  return "The checked module includes a timer wrapper and both bodies of its local thunk. \
    Debug.Header.model witnesses a visible host request with the original UInt32 milliseconds \
    and no modeled heap change before lean_apply_1 calls the checked closure on boxed unit. \
    No caller-supplied execution proof of the closure is required. The root result is \
    existential in traces and specifies no elapsed time." ++ contracts ++
    " It covers terminating typed source runs with related, cast arguments" ++ everyAnswersScope

/-- Calls that read once cells use their actual typed map. Only the
checked initializer result constructs the initial caller graph. -/
private def stored? (env : Environment) (type : Expr) :
    Option (Array String × String × ClaimMemories) := do
  if type.isAppOfArity ``Debug.Header.Runs 4 then
    let input := type.getArg! 0
    let file := type.getArg! 1
    guard (type.getArg! 2 == input)
    let (config, warm) ← TableScope.details? env input file 1
    let scope ← timerScope? env input file type.appArg!
    return (warm ++ #["CountsReady entry"] ++ routePremises config, scope, .any)
  let (_, code, start) ← TableScope.initialized? env type ``Debug.Header.afterGraphs none 1
  let after := type.getForallBody.appArg!
  guard (after.isAppOfArity ``Debug.Header.afterGraphs 4 && after.appArg! == code)
  let scope ← timerScope? env (after.getArg! 0) (after.getArg! 1) code
  return (#[], start.scope ++ ". The checked source and Clight initializers run from the \
    initial memory. The reader uses the resulting values on every HeapGraph.Extended \
    over that heap, with its own universally quantified answers. " ++ scope,
    .reached (.graph "HeapGraph.Extended" #[routeTiePremise]))

/-- Check the counted invariants needed by a returning trace. -/
private def printConfig (config : Expr) : Bool :=
  let need := config.getArg! 0
  config.appArg!.isConstOf ``Bool.false &&
    [0, 1, 4, 7].all fun i => (need.getArg! i).isConstOf ``Bool.true

/-- A checked writer must belong to this reader, have empty tables and
agree on the heap requirements. Check the actual common-program proof. -/
private def checkWriter (env : Environment) (body config expected : Expr) : Option Unit := do
  let input := body.getArg! 0
  let io := body.getArg! 1
  let stderr := body.getArg! 3
  let some name := input.constName? | none
  let ns := name.modifyBase Name.getPrefix
  let out := ns ++ `stderr
  guard (name == ns ++ `input && io.isConstOf (out ++ `input) &&
    stderr.isConstOf (out ++ `checkedFile))
  let (other, values, false) ← StreamClaim.checkedFile? env io stderr | none
  guard (values.isEmpty && config == other)
  let reader ← env.find? (ns ++ `refines)
  let writer ← env.find? (out ++ `writer)
  let pair ← env.find? (out ++ `pair)
  guard (reader.type == expected && writer.type == mkApp2 (mkConst ``Debug.Print.Stderr) io stderr &&
    pair.type == mkApp2 (mkConst ``Debug.Print.Pair) input io)

private def mergeScope : String :=
  "The kernel checks the stderr export, both files, their merge, the shared code addresses, \
    the getter prototypes and initial memory. "

/-- The original empty-table theorem constructs caller graphs. -/
private def merge? (env : Environment) (body : Expr) :
    Option (Array String × String × ClaimMemories) := do
  let input := body.getArg! 0
  let file := body.getArg! 2
  let some name := input.constName? | none
  guard (file.isConstOf (name.modifyBase Name.getPrefix ++ `checkedFile))
  let (config, statics, false) ← StreamClaim.checkedFile? env input file | none
  guard (statics.isEmpty && printConfig config)
  checkWriter env body config (mkApp3 (mkConst ``Debug.Print.ProgramRuns) input file input)
  return (#[callbacks, methods], mergeScope ++ printScope,
    .reached (.graph "HeapGraph.Extended" #[routeTiePremise]))

/-- A trace with globals consumes an already represented heap. A caller
must supply these placements even for the concrete merged program. -/
private def reached? (env : Environment) (body : Expr) (merged : Bool) :
    Option (Array String × String × ClaimMemories) := do
  let input := body.getArg! 0
  let file := body.getArg! (if merged then 2 else 1)
  let some name := input.constName? | none
  guard (name == name.modifyBase Name.getPrefix ++ `input)
  let (config, warm) ← TableScope.details? env input file 1
  guard (!warm.isEmpty && printConfig config)
  let expected := mkApp3 (mkConst ``Debug.Print.ReachedRuns) input file input
  if merged then checkWriter env body config expected else guard (body == expected)
  let cells := if warm.contains warmPremise then #["TypedCells caller"] else #[]
  let link := if merged then #[] else #[linkedStderr]
  let premises := warm ++ cells ++ #["HeapHeld .all at entry", "Live roots for all stream channels"] ++
    link ++ #[callbacks, methods]
  let scope := (if merged then mergeScope else "") ++
    "The caller supplies a represented heap, the recorded static and once-cell placements, \
      and live stream roots. A returning trace passes its original message pointer to the \
      checked lean_io_eprintln implementation. It requires IO.ok on unit, checks the zero \
      tag, drops the result and applies the continuation to boxed unit. The trace is \
      existential and no device output is specified. The claim covers terminating typed \
      source runs with related, cast arguments" ++ everyAnswersScope
  return (premises, scope, .any)

/-- Only the original bare member with its checked file qualifies. Avoid
classifying extra premises or a different member as the root certificate. -/
def read? (env : Environment) (type : Expr) : Option (Array String × String × ClaimMemories) := do
  let body := type.consumeMData
  if body.isAppOfArity ``Debug.Header.Runs 4 ||
      body.getForallBody.isAppOfArity ``EvaluatedOrderedRuns 14 ||
      body.getForallBody.isAppOfArity ``EvaluatedStaticRuns 13 then return ← stored? env body
  if body.isAppOfArity ``Debug.Print.MergedRuns 4 then return ← merge? env body
  if body.isAppOfArity ``Debug.Print.ReachedRuns 3 then return ← reached? env body false
  if body.isAppOfArity ``Debug.Print.MergedReached 4 then return ← reached? env body true
  let checked := body.isAppOfArity ``Debug.ThunkRuns 5
  let printed := body.isAppOfArity ``Debug.Print.ProgramRuns 3
  guard (checked || printed || body.isAppOfArity ``Debug.ProgramRuns 3)
  let input := body.getArg! 0
  let file := body.getArg! 1
  let some name := input.constName? | none
  guard (body.getArg! 2 == input && file.isConstOf (name.modifyBase Name.getPrefix ++ `checkedFile))
  let (config, statics, false) ← StreamClaim.checkedFile? env input file | none
  guard statics.isEmpty
  let memory := ClaimMemories.reached (.graph "HeapGraph.Extended" #[routeTiePremise])
  if printed then
    guard (printConfig config)
    return (#[linkedStderr, callbacks, methods], printScope, memory)
  if checked then
    callbackMembers env (name.modifyBase Name.getPrefix) (body.getArg! 3) (body.getArg! 4)
    return (#[], localThunk ++ scope, memory)
  return (#[callbacks], scope, memory)

end CertiLeanCertify.DebugClaim

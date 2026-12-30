/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.CallbackStartup
public import CertiLean.Tactic.Certify.Report.Claim.ProcessDomain
public import CertiLean.Tactic.Certify.Report.Claim.Table

/-!
# Process collector claims

Only the complete reached or graph statement is recognized. The complete
claims include all the binders for ordinary contracts, process
classes, slot maps, answers, code pointers and entry memories.
-/

public meta section

namespace CertiLeanCertify.ProcessScope

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Tactic.Certify

/-- The current block proof starts from the actual caller memory. -/
def placement : String :=
  "FixedTask.Physical at entry (each registered slot holds a persistent finished task, \
    a tagged or persistent result and its actual TaskBlock with cleared manager)"

/-- All general process operations are conditional on their real runtime
contracts. A shared task can complete on another thread before a get. -/
private def runtime? (ordinary : Expr) : Option CountedRuntime := do
  let contracts ← Answers.contractNames? ordinary
  return { externs := true, asked := contracts.map (·.replace "`" "") ++
    ["lean_io_process_spawn consuming the launch record with the supplied launch or error answer",
     "lean_io_process_child_take_stdin consuming the child and retaining its four fields",
     "lean_io_process_child_wait borrowing the child and returning the supplied status or error",
     "lean_task_get_own reading the current finished task block after scheduled changes"] }

/-- Check every switch used by the process table. -/
private def agrees (env : Environment) (file config : Expr) : Bool :=
  let needs := config.getArg! 0
  let tag := (unfoldNamed env file).getArg! 10
  (tag.isAppOfArity ``Option.none 1 ||
    (tag.isAppOfArity ``Option.some 2 && tag.appArg!.isAppOfArity ``PLift.up 2)) &&
    [0, 2, 3, 4, 9, 10, 11].all fun i => (needs.getArg! i).isConstOf ``Bool.true

/-- Both the caller-supplied and the initialized worlds use these same
process and scheduling contracts. -/
private def processScope (runtime : CountedRuntime) : String :=
  runtime.scope ++ ". The file builds task closures with the program's code pointers. \
    Only terminating typed source runs under the process contracts are covered. File and process \
    handles have distinct plain classes. Launch answers respect the stdio modes and retain the \
    selected input string on path errors. Other threads may act at scheduled runtime calls. \
    An ordinary get requires completion. The no-input writer can instead use a registered \
    persistent task. The proof preserves its actual result block through scheduled changes. This claim covers no OS \
    behavior, worker computation or progress guarantee"

/-- State the domain of the supplied call family separately from the
closure bodies whose runs follow from the recorded code. -/
private def callbackPremise : String :=
  "ChildProcess.Callbacks at each depth (the supplied calls preserve counted objects, \
    constructors and caller locals and return objects. Every such call outside the checked \
    list must run the internal C function at its code pointer while preserving the counted \
    heap, warm caller frame and registered task blocks)"

/-- The checked list is literal in the theorem. A caller can choose the
empty outside relation when only these closures are invoked. -/
private def callbackScope (names : List Name) : String :=
  let targets := if names.isEmpty then "The file supplies no closure targets"
    else "The file proves each nested call to " ++ String.intercalate ", " (names.map toString)
  ". " ++ targets ++ ". Other callbacks require ChildProcess.Callbacks at each depth"

/-- Process readers have no unconditional call theorem at arbitrary
memories. The graph proofs construct a memory for each extended source
heap. They do not quantify over every realization of that heap. -/
private def graphMemories : ClaimMemories :=
  .reached (.graph "HeapGraph.Extended"
    #["only the memories constructed for HeapGraph.Extended"])

/-- Check the entire replay, including both answer binders, the order
of the calls and the final once store supplying a physical task. -/
private def initialized? (env : Environment) (type : Expr) :
    Option (Array String × String × ClaimMemories) := do
  let body := type.getForallBody
  let nested := body.appArg!.isAppOfArity ``ChildProcess.CallbackInstalled 4
  let reader := if nested then ``ChildProcess.CallbackInstalled else ``ChildProcess.Installed
  let (config, plan, start) ← TableScope.initialized? env type reader
    (ordered := mkConst ``PublicationRuns)
  guard (agrees env (body.appArg!.getArg! 1) config)
  let (ordinary, built) ← if nested then do
      guard (plan.isAppOfArity ``ChildProcess.CallbackPlan.mk 2)
      guard (((config.getArg! 0).getArg! 1).isConstOf ``Bool.true)
      let (_, names) ← plan.appArg!.listLit?
      pure (plan.getArg! 0, some (← names.mapM (·.name?)))
    else pure (plan, none)
  let (_, units) ← (unfoldNamed env (body.getArg! 7)).listLit?
  let mut order := body.getArg! 8
  for _ in [:units.length - 1] do
    order := order.appArg!
  guard (order.isAppOfArity ``InitializerOrder.fill 2)
  let runtime ← runtime? ordinary
  let scope := start.scope ++ ". The checked source and Clight initializers run in dependency \
    order from the initial memory. The last once store publishes a persistent finished task \
    with its actual result block. The proof constructs every finite HeapGraph.Extended over \
    that heap and preserves the task and tables. The reader runs with its own universally \
    quantified answers under " ++ processScope { runtime with nested } ++
    (built.map callbackScope).getD "" ++ (if nested then "" else ".")
  return (if nested then #[callbackPremise] else #[], scope,
    graphMemories)

/-- Check the first member, ordinary entries, initialization and caller obligations. -/
def form? (env : Environment) (type : Expr) : Option (Array String × String × ClaimMemories) := do
  let type := type.consumeMData
  if type.getForallBody.isAppOfArity ``PublicationRuns 14 then
    return ← initialized? env type
  let (input, file, ordinary, graphs, built) ← details? type
  let (config, warm) ← TableScope.details? env input file
  guard (agrees env file config)
  let runtime ← runtime? ordinary
  if built.isSome then guard (((config.getArg! 0).getArg! 1).isConstOf ``Bool.true)
  let scope := processScope { runtime with nested := built.isSome } ++
    (built.map callbackScope).getD ""
  let premises := warm ++ (if warm.contains warmPremise then #["TypedCells caller"] else #[]) ++
    #["CodePointers program context codes", placement] ++
    (if built.isSome then #[callbackPremise] else #[])
  if graphs then
    let held := #["HeapHeld .all codes True at the warm starting heap"] ++
      (if config.appArg!.isConstOf ``Bool.true then #["ByteStorage at the warm starting heap"] else #[])
    return (premises ++ held, scope ++ everyAnswersScope ++ ". The proof constructs every finite HeapGraph.Extended \
        over the warm starting heap while preserving the task blocks and globals.",
      graphMemories)
  return (premises.push scalarsPremise, scope ++ TableScope.staticOnlyScope,
    .reached TableScope.staticOnly)

end CertiLeanCertify.ProcessScope

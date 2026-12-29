/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Address.Codes
public import CertiLean.Tactic.Certify.Address.Initial
public import CertiLean.Tactic.Certify.Report.Claim.Table

/-!
# Reading checked address claims

The external and the source read the same placement. The entry
allocation must carry the chosen source address map. An ordinary
integer comparison has no authority to choose addresses.
-/

public meta section

namespace CertiLeanCertify.AddressScope

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify

/-- Exact first-order statement, including the placement at both uses. -/
def Claim (input : Closing.Input) (file : CheckedTable.File input)
    (ordinary : List Contract.Entry) : Prop :=
  ∀ (gives : Source.Model.ForeignAnswers) (p : Address.Placement) (origin : BlockAllocation)
      (rt : MpzGhost → Runtime.Interface),
    RouteRuntime input.program rt (.tables gives) (ordinary ++ Address.entries p) →
    ∀ (value : Name → SourceValue),
      (∀ e ∈ file.module.cells, GeneratedValueType (value e.1) e.2.1) →
    ∀ codes : Name → Value,
      CountedStaticReachedRunsAt codes input.program
        (fun a heap => rt (MpzGhost.withMalloc a heap).headed)
        Program.GeneratedMainInlineHeader.identifiers.projection
        ((Address.source file p origin value gives).closeCallsAt file.globals file.declarations)
        (nonvoidEntries input.declaration.params.toList)
        (fun s reserved a m => ScalarsFilled (file.warm value) s reserved a m ∧ origin.Extends a)
        input.function input.declaration input.code

/-- Higher-order sites use the actual code map and chosen application depth. -/
def CallbackClaim (input : Closing.Input) (file : CheckedTable.File input)
    (ordinary : List Contract.Entry) : Prop :=
  ∀ (gives : Source.Model.ForeignAnswers) (p : Address.Placement) (origin : BlockAllocation)
      (rt : MpzGhost → Runtime.Interface),
    RouteRuntime input.program rt (.tables gives) (ordinary ++ Address.entries p) →
    ∀ (value : Name → SourceValue),
      (∀ e ∈ file.module.cells, GeneratedValueType (value e.1) e.2.1) →
    ∀ (codes : Name → Value) (calls : SourceCalls) (depth : Nat),
      CodePointers input.program (input.resolved.context input.runtime) codes →
      file.Callbacks value rt codes calls depth →
      CountedStaticReachedRunsAt codes input.program
        (fun a heap => nestedRouteBase input.program rt (depth + 1) (MpzGhost.withMalloc a heap).headed)
        Program.GeneratedMainInlineHeader.identifiers.projection
        ((file.source (Address.table p origin) value (MatchedApplyClosure calls) gives).closeCallsAt
          file.globals file.declarations)
        (nonvoidEntries input.declaration.params.toList)
        (fun s reserved a m => ScalarsFilled (file.warm value) s reserved a m ∧ origin.Extends a)
        input.function input.declaration input.code

/-- Use the exact syntax of an unread scalar field. -/
private def unread (template : Template) : Template :=
  let pattern := template.pattern.replace fun e =>
    if e.isAppOfArity ``ScalarsFilled 5 then
      some (mkApp3 (e.getArg! 0) (e.getArg! 2) (e.getArg! 3) (e.getArg! 4))
    else none
  { template with pattern }

/-- The full quantified type determines both branch switches. -/
private def matched? (type : Expr) : Option (Expr × Expr × Expr × Bool × Bool) := do
  guard (type.getForallBody.isAppOfArity ``CountedStaticReachedRunsAt 10)
  let plain := template% Claim
  let calls := template% CallbackClaim
  [(plain, false, true), (calls, true, true), (unread plain, false, false),
    (unread calls, true, false)].findSome? fun (pattern, nested, scalars) => do
      let #[input, file, ordinary] ← pattern.instance? type | none
      return (input, file, ordinary, nested, scalars)

/-- The address map is stable on the caller graph throughout the run. -/
def placement : String :=
  "BlockAllocation.Extends origin (the original object-to-block map is preserved at entry)"

/-- All applied closures must be backed by actual code in the program. -/
def callbacks : String :=
  "ArgumentClosuresRun calls (CodePointers and counted executions at the selected nesting \
    depth for every matched application)"

/-- The scope spells out the boundary between the checked cast and
numeric address placement, including its lifetime. -/
def addresses : String :=
  " For each fixed LP64 placement, lean_ptr_addr borrows an object, runs the checked cast \
    and obtains the address of the resulting token from that placement. Immediate words \
    are unchanged. Heap observations require a live, placed object from the original graph. \
    The claim does not cover observations of newly allocated objects."

/-- Ordinary runtime entries retain their own scope and checks. -/
private def runtime? (ordinary : Expr) (nested : Bool) : Option CountedRuntime := do
  let contracts ← Answers.contractNames? ordinary
  return { externs := true, nested, asked := contracts.map (·.replace "`" "") ++
    ["lean_ptr_addr at the given LP64 placement"] }

/-- Keep the ordinary caller and callback conditions in every result. -/
def form? (env : Environment) (type : Expr) :
    Option (Array String × String × ClaimMemories) := do
  let codes := TableScope.hasCodeMap type.getForallBody
  if codes || type.getForallBody.isAppOfArity ``EvaluatedOrderedRuns 14 ||
      type.getForallBody.isAppOfArity ``EvaluatedStaticRuns 13 then
    let (config, ordinary, start) ← if codes then TableScope.withCodes? env type ``Address.afterCodes
      else TableScope.replayed? env type ``Address.afterGraphs none
    let nested := (config.getArg! 0 |>.getArg! 1).isConstOf ``Bool.true
    let runtime ← runtime? ordinary nested
    let installed := if codes then
        " Initializers and reader use the same program code pointers." else ""
    let scope := start.scope ++ ". Startup initializes the cells in dependency order." ++
      installed ++ " The reader constructs a memory for every extended graph and runs under " ++
      runtime.scope ++ "." ++ addresses
    return (if nested then #[callbacks] else #[], scope,
      .reached (.graph "HeapGraph.Extended" #[routeTiePremise]))
  let initial := type.isAppOfArity ``Address.FromInitial 4
  if initial || type.isAppOfArity ``Address.GraphRuns 4 then
    let input := type.getArg! 0
    guard (type.getArg! 2 == input)
    let (config, warm) ← TableScope.file? env input (type.getArg! 1)
    let nested := (config.getArg! 0 |>.getArg! 1).isConstOf ``Bool.true
    let runtime ← runtime? type.appArg! nested
    if initial then
      guard warm.isEmpty
      return (if nested then #[callbacks] else #[],
        runtime.scope ++ ". The check constructs the initialized memory and every caller graph " ++
        "with the program's own code pointers." ++ addresses ++ everyAnswersScope,
        .reached (.graph "HeapGraph.Extended" #[routeTiePremise]))
    let premises := warm ++ #["HeapHeld at the file's starting layout"] ++
      (if config.appArg!.isConstOf ``Bool.true then #["ByteStorage at the warm starting heap"] else #[]) ++
      (if nested then #[callbacks] else #[])
    return (premises, runtime.scope ++ ". The reader constructs every caller graph." ++
      addresses ++ everyAnswersScope, .reached (.graph "HeapGraph.Extended" #[routeTiePremise]))
  let (input, file, ordinary, nested, scalars) ← matched? type
  let (config, warm) ← TableScope.file? env input file
  let needs := config.getArg! 0
  guard (needs.getArg! 1 == toExpr nested && needs.getArg! 3 == toExpr scalars)
  let runtime ← runtime? ordinary nested
  let premises := warm ++ (if scalars then #[scalarsPremise] else #[]) ++
    #[placement] ++ (if nested then #[callbacks] else #[])
  let reached := ReachedMemories.static (routePremises config)
  return (premises, runtime.scope ++ staticReachedScopeUnder reached.others ++ addresses, .reached reached)

end CertiLeanCertify.AddressScope

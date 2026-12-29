/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Directory.Codes
public import CertiLean.Tactic.Certify.Report.Claim.Table

/-!
# Directory read claims

Check the binders, the additional runtime contract, the source operation
and the placement together. The entry allocation maps the same address
to the same slot that the runtime uses for every empty listing.
-/

public meta section

namespace CertiLeanCertify.DirectoryScope

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify

/-- The complete first-order statement, with the same values and answers
on the source and Clight sides. -/
def Claim (input : Closing.Input) (file : CheckedTable.File input)
    (ordinary : List Contract.Entry) : Prop :=
  ∀ (gives : Source.Model.ForeignAnswers) (root : SourceAddress) (slot : Block)
      (base : MpzGhost → Runtime.Interface),
    RouteRuntime input.program base (.tables gives) (ordinary ++ DirectoryRead.entries slot gives) →
    ∀ (value : Name → SourceValue),
      (∀ e ∈ file.module.cells, GeneratedValueType (value e.1) e.2.1) →
    ∀ codes : Name → Value,
      CountedStaticReachedRunsAt codes input.program
        (fun entry heap => base (MpzGhost.withMalloc entry heap).headed)
        Program.GeneratedMainInlineHeader.identifiers.projection
        ((DirectoryRead.source file root value gives).closeCallsAt file.globals file.declarations)
        (nonvoidEntries input.declaration.params.toList)
        (fun s reserved allocation memory =>
          ScalarsFilled (file.warm value) s reserved allocation memory ∧
          DirectoryRead.Placed root slot allocation)
        input.function input.declaration input.code

/-- The higher-order statement additionally binds the code map, the callback
relation and its depth, all at the same file and runtime. -/
def CallbackClaim (input : Closing.Input) (file : CheckedTable.File input)
    (ordinary : List Contract.Entry) : Prop :=
  ∀ (gives : Source.Model.ForeignAnswers) (root : SourceAddress) (slot : Block)
      (base : MpzGhost → Runtime.Interface),
    RouteRuntime input.program base (.tables gives) (ordinary ++ DirectoryRead.entries slot gives) →
    ∀ (value : Name → SourceValue),
      (∀ e ∈ file.module.cells, GeneratedValueType (value e.1) e.2.1) →
    ∀ (codes : Name → Value) (calls : SourceCalls) (depth : Nat),
      CodePointers input.program (input.resolved.context input.runtime) codes →
      file.Callbacks value base codes calls depth →
      CountedStaticReachedRunsAt codes input.program
        (fun entry heap => nestedRouteBase input.program base (depth + 1)
          (MpzGhost.withMalloc entry heap).headed)
        Program.GeneratedMainInlineHeader.identifiers.projection
        ((file.source (Source.Model.DirectoryRead.full root gives) value
          (MatchedApplyClosure calls) gives).closeCallsAt file.globals file.declarations)
        (nonvoidEntries input.declaration.params.toList)
        (fun s reserved allocation memory =>
          ScalarsFilled (file.warm value) s reserved allocation memory ∧
          DirectoryRead.Placed root slot allocation)
        input.function input.declaration input.code

/-- The exact alternate syntax used by ScalarForm.unread. -/
private def unread (template : Template) : Template :=
  let pattern := template.pattern.replace fun e =>
      if e.isAppOfArity ``ScalarsFilled 1 then
        some (.lam `state (mkConst ``CertiLean.Runtime.State) (e.appArg!.liftLooseBVars 0 1) .default)
      else none
  { template with pattern }

/-- Distinguish callback and scalar conditions before looking at the file. -/
private def matched? (type : Expr) : Option (Expr × Expr × Expr × Bool × Bool) := do
  guard (type.getForallBody.isAppOfArity ``CountedStaticReachedRunsAt 10)
  let plain := template% Claim
  let calls := template% CallbackClaim
  [(plain, false, true), (calls, true, true), (unread plain, false, false),
    (unread calls, true, false)].findSome? fun (pattern, callbacks, scalars) => do
      let #[input, file, ordinary] ← pattern.instance? type | none
      return (input, file, ordinary, callbacks, scalars)

/-- The offset-zero slot must be fixed for the duration of the call.
The graph theorem constructs this slot before it places the arguments. -/
def placement : String :=
  "DirectoryRead.Placed entry (the empty array's address is below the entry frontier and \
    maps to the fixed runtime slot)"

/-- No application is exempt, including any made by a helper in this file. -/
def callbacks : String :=
  "ArgumentClosuresRun calls (CodePointers and RouteForeignClosuresAt at each nesting depth \
    for every matched application, with no exempt functions)"

/-- Only the checked directory operation adds a contract. All ordinary
contracts must be recognized by the standard counted route. -/
private def runtime? (ordinary : Expr) (nested : Bool) : Option CountedRuntime := do
  let contracts ← Answers.contractNames? ordinary
  return { externs := true, nested, asked := contracts.map (·.replace "`" "") ++
    ["lean_io_read_dir on a borrowed path with the given error or listing, one retained path \
      reference per entry and the shared persistent array on an empty listing"] }

/-- A checked table with directory slots runs on every extension of
the initialized graph. Retain callback requirements for higher-order files. -/
private def initialized? (env : Environment) (type : Expr) :
    Option (Array String × String × ClaimMemories) := do
  let codes := TableScope.hasCodeMap type.getForallBody
  let (config, ordinary, start) ← if codes then
      TableScope.withCodes? env type ``DirectoryRead.afterCodes (some 4)
    else TableScope.initialized? env type ``DirectoryRead.afterGraphs
  let nested := (config.getArg! 0 |>.getArg! 1).isConstOf ``Bool.true
  let runtime ← runtime? ordinary nested
  let installed := if codes then
      " Initializers and reader use the same program code pointers." else ""
  let scope := start.scope ++ ". The checked source and Clight initializers run in dependency \
    order from the initial memory." ++ installed ++ " The reader installs its shared persistent \
    empty array in the next fresh block. For every finite HeapGraph.Extended over that heap, the proof \
    constructs the target memory and preserves the tables and slot. The reader runs under " ++
    runtime.scope ++ ", with its own universally quantified answers."
  return (if nested then #[callbacks] else #[], scope,
    .reached (.graph "HeapGraph.Extended" #[routeTiePremise, placement]))

/-- Check the input, definition of the file, answer binders and all conditions
of the reached claim, or the entire closed graph statement. -/
def form? (env : Environment) (type : Expr) : Option (Array String × String × ClaimMemories) := do
  let type := type.consumeMData
  if TableScope.hasCodeMap type.getForallBody ||
      type.getForallBody.isAppOfArity ``EvaluatedOrderedRuns 14 ||
      type.getForallBody.isAppOfArity ``EvaluatedStaticRuns 13 then
    return ← initialized? env type
  if type.isAppOfArity ``DirectoryRead.GraphRuns 4 then
    let input := type.getArg! 0
    guard (type.getArg! 2 == input)
    let (config, warm) ← TableScope.details? env input (type.getArg! 1)
    let nested := (config.getArg! 0 |>.getArg! 1).isConstOf ``Bool.true
    let runtime ← runtime? type.appArg! nested
    let premises := warm ++ #["HeapHeld .all at the warm starting heap"] ++
      (if config.appArg!.isConstOf ``Bool.true then #["ByteStorage at the warm starting heap"] else #[]) ++
      (if nested then #[callbacks] else #[])
    let scope := runtime.scope ++ ". The proof installs the empty array in the next fresh \
      block before constructing every finite HeapGraph.Extended over that heap, including \
      strings, arrays, closures, references and opaque objects. Every empty listing returns \
      the same slot. The program's globals and once cells must already be warm." ++ everyAnswersScope
    return (premises, scope, .reached (.graph "HeapGraph.Extended" #[routeTiePremise, placement]))
  let (input, file, ordinary, nested, scalars) ← matched? type
  let (config, warm) ← TableScope.details? env input file
  let needs := config.getArg! 0
  guard (needs.getArg! 1 == toExpr nested && needs.getArg! 3 == toExpr scalars)
  let runtime ← runtime? ordinary nested
  let premises := warm ++ (if scalars then #[scalarsPremise] else #[]) ++
    #[placement] ++ (if nested then #[callbacks] else #[])
  let reached := ReachedMemories.static (routePremises config)
  return (premises, runtime.scope ++ staticReachedScopeUnder reached.others, .reached reached)

end CertiLeanCertify.DirectoryScope

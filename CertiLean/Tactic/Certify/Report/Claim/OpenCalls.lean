/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.OpenCalls.Check
public import CertiLean.Tactic.Certify.Report.Claim.Table

/-!
# Reading a claim about a separately linked external call

Read the entire statement. The caller, implementation, contract and
source all have to refer to the same checked import list. Each imported
function stays visible as a premise, even when it is the only one.
-/

public meta section

namespace CertiLeanCertify.OpenScope

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify

/-- The caller does not get to choose the external contracts. The claim
quantifies over every provider with a proof for these signatures. -/
def Claim (input : Closing.Input) (file : CheckedTable.File input)
    (ordinary : List Contract.Entry) (i : OpenCalls.Imports) : Prop :=
  ∀ (gives : Source.Model.ForeignAnswers) (origin : BlockAllocation)
      (impl : i.Index → OpenCalls.Implementation),
    i.Agreement origin impl → ∀ rt : MpzGhost → Runtime.Interface,
    RouteRuntime input.program rt (.tables gives) (ordinary ++ i.entries impl) →
    ∀ (value : Name → SourceValue),
      (∀ e ∈ file.module.cells, GeneratedValueType (value e.1) e.2.1) →
    ∀ codes : Name → Value,
      CountedStaticReachedRunsAt codes input.program
        (fun a heap => rt (MpzGhost.withMalloc a heap).headed)
        Program.GeneratedMainInlineHeader.identifiers.projection
        ((file.source (i.table impl) value (Source.Model.primsAt file.smallTags).applyClosure gives).closeCallsAt file.globals file.declarations)
        (nonvoidEntries input.declaration.params.toList)
        (fun s reserved a m => ScalarsFilled (file.warm value) s reserved a m ∧ origin.Extends a)
        input.function input.declaration input.code

/-- Higher-order sites use the actual code map and chosen application depth. -/
def CallbackClaim (input : Closing.Input) (file : CheckedTable.File input)
    (ordinary : List Contract.Entry) (i : OpenCalls.Imports) : Prop :=
  ∀ (gives : Source.Model.ForeignAnswers) (origin : BlockAllocation)
      (impl : i.Index → OpenCalls.Implementation),
    i.Agreement origin impl → ∀ rt : MpzGhost → Runtime.Interface,
    RouteRuntime input.program rt (.tables gives) (ordinary ++ i.entries impl) →
    ∀ (value : Name → SourceValue),
      (∀ e ∈ file.module.cells, GeneratedValueType (value e.1) e.2.1) →
    ∀ (codes : Name → Value) (calls : SourceCalls) (depth : Nat),
      CodePointers input.program (input.resolved.context input.runtime) codes →
      file.Callbacks value rt codes calls depth →
      CountedStaticReachedRunsAt codes input.program
        (fun a heap => nestedRouteBase input.program rt (depth + 1) (MpzGhost.withMalloc a heap).headed)
        Program.GeneratedMainInlineHeader.identifiers.projection
        ((file.source (i.table impl) value (MatchedApplyClosure calls) gives).closeCallsAt
          file.globals file.declarations)
        (nonvoidEntries input.declaration.params.toList)
        (fun s reserved a m => ScalarsFilled (file.warm value) s reserved a m ∧ origin.Extends a)
        input.function input.declaration input.code

/-- The full, literal list used in the agreement hypothesis. -/
private def imports? (env : Environment) (i : Expr) : Option (List String) := do
  let checked := unfoldNamed env i
  guard (checked.isAppOfArity ``OpenCalls.checked 2)
  let (_, items) ← (checked.getArg! 0).listLit?
  guard (!items.isEmpty)
  items.mapM fun item => do
    guard (item.isAppOfArity ``OpenCalls.Import.mk 7)
    let name ← (item.getArg! 0).name?
    let .lit (.strVal symbol) := item.getArg! 1 | none
    let unprototyped := item.getArg! 6
    if unprototyped.isConstOf ``Bool.true then
      guard (emptyList env (item.getArg! 3))
      let (_, dropped) ← (item.getArg! 2).listLit?
      guard (dropped.all (·.isConstOf ``Bool.true))
      return s!"{name} ({symbol}, no prototype)"
    guard (unprototyped.isConstOf ``Bool.false)
    return s!"{name} ({symbol})"

/-- Preserve the provider, entry memory, runtime and callback restrictions. -/
def form? (env : Environment) (type : Expr) :
    Option (Array String × String × ClaimMemories) := do
  let (#[input, file, ordinary, i], nested, scalars) ←
    TableScope.reached? type (template% Claim) (template% CallbackClaim) | none
  let (config, warm) ← TableScope.file? env input file
  let needs := config.getArg! 0
  guard (needs.getArg! 1 == toExpr nested && needs.getArg! 3 == toExpr scalars)
  let names ← imports? env i
  let contracts ← Answers.contractNames? ordinary
  let runtime : CountedRuntime :=
    { externs := true, nested, asked := contracts.map (·.replace "`" "") }
  let agreement := "OpenCalls.Imports.Agreement (source and C contracts agree for " ++
    String.intercalate ", " names ++ ")"
  let premises := #[agreement, "BlockAllocation.Extends origin at entry"] ++ warm ++
    (if scalars then #[scalarsPremise] else #[]) ++
    (if nested then #["ArgumentClosuresRun calls at the selected depth with CodePointers"] else #[])
  let excluded ← TableScope.exclusions? env file
  let unused := if excluded.isEmpty then "" else
    " The body checks exclude calls to unused runtime operations declared in the same file."
  let scope := runtime.scope ++ TableScope.staticOnlyScope ++
    " Each imported operation needs a separate proof for its exact prototype and effects." ++ unused
  return (premises, scope, .reached TableScope.staticOnly)

end CertiLeanCertify.OpenScope

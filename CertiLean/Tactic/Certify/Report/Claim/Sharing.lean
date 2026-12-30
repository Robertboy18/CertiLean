/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Sharing.Graphs
public import CertiLean.Tactic.Certify.Report.Claim.Table

/-!
# Reading graph certificates for State.shareCommon

A checked sharing file must have the exact member, matching storage,
the release and callback checks enabled, and recognized ordinary entries.
-/

public meta section

namespace CertiLeanCertify.SharingScope

open Lean CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Tactic.Certify

/-- The host calls real factory closures in addition to the surrounding
wrapper's own callback obligations. -/
def callbacks : String :=
  "ArgumentClosuresRun calls (RouteForeignClosures with no exempt names. The factory's \
    map and set methods and all ordinary applications must execute checked functions \
    silently in this program and preserve the caller's counted heap invariants.)"

/-- Methods in the additional claim must preserve the exact string and
scalar-array contents, including those returned by earlier callbacks. -/
def exactCallbacks : String :=
  "Sharing.Methods calls (The factory methods and ordinary closure applications must \
    run silently as their checked C functions in the base runtime, preserve caller locals, \
    keep constructor and count invariants, return objects, and preserve the exact string \
    and scalar-array data of the resulting heap.)"

/-- Read both the entry heap and callback requirements of a sharing proof. -/
def form? (env : Environment) (type : Expr) :
    Option (Array String × String × ClaimMemories) := do
  let body := type.consumeMData
  let extended := body.isAppOfArity ``Sharing.ExtendedRuns 4
  let stored := body.isAppOfArity ``Sharing.ReachedRuns 4
  guard (stored || extended || body.isAppOfArity ``Sharing.Runs 4)
  let input := body.getArg! 0
  guard (body.getArg! 2 == input)
  let (config, warm) ← TableScope.details? env input (body.getArg! 1) 1
  guard (warm.isEmpty == !stored && config.appArg!.isConstOf ``Bool.true)
  guard ([0, 2, 3, 4, 5].all fun i => ((config.getArg! 0).getArg! i).isConstOf ``Bool.true)
  if extended then guard (((config.getArg! 0).getArg! 6).isConstOf ``Bool.false)
  let entries ← Answers.contractNames? body.appArg!
  let rt : CountedRuntime := { externs := true, asked := entries.map (·.replace "`" "") }
  let visits := if extended then
      "A map hit accepts any well-formed constructor. For a copy the constructor's scalar \
      span must be word aligned and may include USize fields. The runtime also copies \
      well-formed strings including the trailing zero, and scalar arrays of every width \
      below 128 whose size and allocation fit LP64. "
    else "Constructors have a word-aligned byte area and no separate USize fields. \
      Strings and other scalar arrays require a map hit. "
  let entry := if stored then
      "The caller supplies a represented heap with the recorded objects and writable byte storage. "
    else "It constructs a caller memory for every extended graph. "
  let scope := "Sharing.model extends " ++ rt.plainScope ++
    " with closure application and the concrete lean_state_sharecommon rule. " ++ entry ++
    "It follows map hits, copies missed \
    constructors, object arrays, byte arrays and heap integers, and checks the set \
    before updating the map. A constructor copy checks the parent's tag, field count \
    and scalar span after all child lookups. " ++ visits ++
    "Immediate words, thunks, tasks, references, external objects, closures and promises \
    pass through without a lookup. Each object-array slot \
    contributes a reference. Factory callbacks determine the representatives, and the \
    updated state and result are packed into fresh pairs. The claim covers \
    terminating typed source runs with related, cast arguments" ++ everyAnswersScope
  if stored then
    let cells := if warm.contains warmPremise then #["TypedCells caller"] else #[]
    return (warm ++ cells ++ #["HeapHeld .all at entry", "ByteStorage at entry",
      "CodePointers for the factory and caller", callbacks], scope, .any)
  return (#[if extended then exactCallbacks else callbacks], scope, .reached (.graph "HeapGraph.Extended" #[routeTiePremise]))

end CertiLeanCertify.SharingScope

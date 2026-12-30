/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Report.Claim.Scopes
public import CertiLean.Tactic.Certify.Streams.Programs
public import CertiLean.Tactic.Certify.Streams.MethodGraphs

/-!
# Claims for a caller of a thread-local stream getter

The ordinary call quantifies over placements. Its graph corollary constructs
the placement before the thread selects its streams. Both retain the same
condition on all callbacks. A second graph theorem derives the callback
runs from the certificates of the program’s methods. Read the entry, switches and static table from
the file in the statement, including when the claim is published by a retry.
-/

public meta section

namespace CertiLeanCertify

open Lean
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd

namespace StreamClaim

/-- The closure condition has an empty list of exceptions. It includes
the stream's stored methods and all the caller's conversions. -/
def callbacks : String :=
  "ArgumentClosuresRun calls (RouteForeignClosuresAt at each nesting depth for every matched \
    closure call, including stream methods and conversions. Each is a run of a function defined \
    in the containing C program, returns an object and preserves the caller's locals, counts and heap \
    invariants. No function is exempt.)"

/-- In the ordinary claim each pointer in the thread belongs to the
entry embedding. Only the graph claim derives this placement. -/
def placement : String :=
  "StdStream.Placed entry (the three thread-local slots hold the entry images of source \
    addresses below the allocation frontier, with aliasing allowed)"

/-- The stream contracts and the domain of the matched source applications. -/
def scope : String :=
  " The file and every containing program with an initial memory and the same external \
    getter declarations are covered. Applied closure code must be defined in the selected \
    program, including any conversion read from a static. The calling thread keeps fixed \
    stdin, stdout and stderr bindings throughout the call. \
    At a getter the selected source root must be live. The zero-argument lean_get_stdin, \
    lean_get_stdout and lean_get_stderr contracts return its pointer and retain one reference. \
    No rebinding or interleaving occurs at a getter. The claim covers terminating typed source \
    runs with related, cast arguments. Each application supplies exactly the missing arguments \
    of a closure of total arity at most 16, with SharedClosureKept for shared closures." ++
  everyAnswersScope

/-- The file contains the first input and has ordinary tag semantics.
Require literal switches before reporting which parts of the tie are needed.
The last flag records whether the theorem needs typed, warm cells. -/
def checkedFile? (env : Environment) (input file : Expr) : Option (Expr × List Expr × Bool) := do
  guard (input.isConst && (input.constName?.bind env.find?).any (·.type.isConstOf ``Closing.Input))
  let file := unfoldNamed env file
  guard (file.isAppOfArity ``CheckedTable.File.mk 10 ||
    file.isAppOfArity ``CheckedTable.File.mk 11 && (file.getArg! 10).isAppOfArity ``Option.none 1)
  guard (file.getArg! 0 == input && (file.getArg! 6).isConstOf ``Bool.false)
  guard (emptyList env (file.getArg! 8) && emptyList env (file.getArg! 9))
  let (_, members) ← (file.getArg! 1).listLit?
  guard (members.head? == some input)
  let module := unfoldNamed env (file.getArg! 4)
  guard (module.isAppOfArity ``BodyModule.mk 5)
  let (_, cells) ← (unfoldNamed env (module.getArg! 4)).listLit?
  let (_, statics) ← (unfoldNamed env (module.getArg! 3)).listLit?
  let config := file.getArg! 5
  let literal (e : Expr) := e.isConstOf ``Bool.false || e.isConstOf ``Bool.true
  guard (config.isAppOfArity ``RouteConfig.mk 2 && literal config.appArg!)
  let needs := config.getArg! 0
  guard (needs.isAppOfArity ``RouteNeeds.mk 12 && needs.getAppArgs.all literal &&
    (needs.getArg! 1).isConstOf ``Bool.true)
  return (config, statics, !cells.isEmpty)

/-- The checked static plan must describe this input's translation unit
and name exactly the pointers of this file. -/
private def staticPlan (env : Environment) (input plan names : Expr) (statics : List Expr) : Bool :=
  let plan := unfoldNamed env plan
  if !plan.isAppOfArity ``StaticPlan.ofTables 4 then false else
  let items := plan.getArg! 0
  if !items.isAppOfArity ``CertiLean.EmitC.Surface.TranslationUnit.items 1 then false else
  let unit := items.appArg!
  if !unit.isAppOfArity ``CertiLean.EmitC.Program.Certificate.surfaceUnit 9 ||
      unit.appArg! != mkApp (mkConst ``Closing.Input.programCertificate) input then false else
  names.listLit?.any fun (_, names) =>
    !statics.isEmpty && names.length == statics.length &&
    (names.zip statics).all fun (entry, stored) =>
      entry.isAppOfArity ``Prod.mk 4 && stored.isAppOfArity ``Prod.mk 4 &&
      entry.getArg! 2 == stored.getArg! 2 && stored.appArg! ==
        mkApp (mkConst ``CertiLean.EmitC.LP64ClightContext.sourceIdentifier) entry.appArg!

/-- The world supplies proofs of the callees at every depth. It need
only agree with the program on code pointers and shared tables. -/
def methodWorld : String :=
  "HeaderWorld (certified callbacks with matching code pointers and shared tables)."

/-- Recognize only the quantified forms produced by the checked-file
generator. In particular, an extra assumption prevents classification. -/
def read? (env : Environment) (type : Expr) : Option (Array String × String × ClaimMemories) := do
  let body := type.consumeMData
  let bare := body.isAppOfArity ``StdStream.ProgramGraphs 3
  let stored := body.isAppOfArity ``StdStream.StaticProgramGraphs 5
  let methods := body.isAppOfArity ``StdStream.ProgramMethods 4
  guard (bare || stored || methods || body.isAppOfArity ``StdStream.ProgramRuns 3)
  let input := body.getArg! 0
  guard (body.getArg! 2 == input)
  let (config, statics, cells) ← checkedFile? env input (body.getArg! 1)
  let warm := if statics.isEmpty then #[] else #[placedAtPremise]
  let warm := if cells then warm ++ #[warmPremise, "TypedCells caller"] else warm
  let premises := warm ++ #["CountsReady entry"] ++ routePremises config ++
    #["CodePointers program context codes", placement, callbacks]
  if !bare && !stored && !methods then
    let runtime : CountedRuntime := {
      nested := true
      externs := true
      asked := ["lean_get_stdin, lean_get_stdout and lean_get_stderr"] }
    return (premises, runtime.scope ++ "." ++ scope, .any)
  guard (!cells)
  -- Both graph theorems must describe the same checked static layout.
  if statics.isEmpty then
    guard (bare || (methods && (body.getArg! 3).isAppOfArity ``Option.none 1))
  else
    let (plan, names) ← if methods then do
        let data := body.getArg! 3
        guard (data.isAppOfArity ``Option.some 2 && data.appArg!.isAppOfArity ``Prod.mk 4)
        pure (data.appArg!.getArg! 2, data.appArg!.getArg! 3)
      else do
        guard stored
        pure (body.getArg! 3, body.getArg! 4)
    guard (staticPlan env input plan names statics)
  let start := if statics.isEmpty then "the empty initial world" else "the checked static objects of the file"
  let graphs := "CheckedTable.canonical with the counted header and table contracts, the stream \
      getter contracts and nested lean_apply_n, at every depth. Every finite HeapGraph.Extended over " ++
    start ++ " has a constructed target heap. The thread may bind all three slots to any live \
      roots in that graph, including aliases. Graphs include shared objects, closures, arrays, \
      strings, references, big numbers, task snapshots, promises and external objects. Graph \
      construction covers no cycles, finalizers or scheduler transitions."
  let (premise, detail) := if methods then
      (methodWorld, " The callback certificates supply the runs at every nesting depth. " ++
        "Outside methods may vary when unreachable from the call and its stream roots.")
    else (callbacks, "")
  return (#[premise], graphs ++ scope ++ detail, .reached (.graph "HeapGraph.Extended" premises))

end StreamClaim

end CertiLeanCertify

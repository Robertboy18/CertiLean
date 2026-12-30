/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.ClosureGraphs
public import CertiLean.Tactic.Certify.Process.Reached
public import CertiLean.Tactic.Certify.Process.Graphs
public import CertiLean.Tactic.Certify.Report.Template

/-!
# Additional domains for the counted process operations

The ordinary Task.get table is only one of the two branches of a call
on a registered task. The new branch applies after the same interleaving.
-/

public meta section

namespace CertiLeanCertify.ProcessScope

open Lean CertiLean.EndToEnd CertiLean.CompCert.V318.Concrete.Runtime

/-- Match the entire reached or graph statement. A callback statement
also identifies the exact list of functions checked by the file. -/
def details? (type : Expr) : Option (Expr × Expr × Expr × Bool × Option (List Name)) := do
  let type := type.consumeMData
  let graphs := type.isAppOfArity ``ChildProcess.GraphRuns 4
  let nested := type.isAppOfArity ``ChildProcess.CallbackGraphRuns 5
  guard (graphs || nested || type.getForallBody.isAppOfArity ``CountedStaticReachedRunsAt 10)
  if let some #[input, file, member, ordinary] :=
      if graphs then some type.getAppArgs else (template% ChildProcess.Reached).instance? type then
    guard (member == input)
    return (input, file, ordinary, graphs, none)
  let #[input, file, member, ordinary, built] ←
    if nested then some type.getAppArgs else (template% ChildProcess.CallbackReached).instance? type
    | none
  guard (member == input)
  let (_, names) ← built.listLit?
  return (input, file, ordinary, nested, some (← names.mapM (·.name?)))

/-- Both forms use the same process table and completed-task cases. -/
def matched? (type : Expr) : Option (Expr × Expr × Expr × Bool) := do
  let (input, file, ordinary, graphs, _) ← details? type
  return (input, file, ordinary, graphs)

/-- Extra contracts and the full disjunction for the one overlapping operation. -/
def domains (names : Array Name) : Array String := Id.run do
  let mut out := #[]
  if names.contains ``IO.Process.spawn then
    out := out.push "IO.Process.spawn: well-shaped SpawnArgs, the given matching Process.Reply, \
      retained error aliases, release of the owned input and a fitting boxed result (Process.Step)"
  if names.contains ``IO.Process.Child.takeStdin then
    out := out.push "IO.Process.Child.takeStdin: the four child fields are object words retained \
      before releasing the child. The result uses them in order (Process.extracted, Process.Step)"
  if names.contains ``IO.Process.Child.wait then
    out := out.push "IO.Process.Child.wait: the borrowed child's fourth field is an external \
      process handle. The given answer is UInt32 status or the event-loop error (Process.Step)"
  if names.contains ``Task.get then
    out := out.push "Task.get: after the preceding changes of other threads, a counted finished \
      task with a permitted release (WaitOp.Step), or a registered persistent finished task \
      with its actual tagged or persistent result (FixedTask.At). A pending task must complete \
      before the calling thread reads it (FixedTask.scheduled)"
  return out

end CertiLeanCertify.ProcessScope

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.WarmModule

/-!
# Dependency order for a chain of object initializers

Start with the cell read by the caller, then follow single-cell dependencies until a
leaf. This is a search procedure. The generator checks each member, read and table at
the program that emitted the initializer.
-/

namespace CertiLean.Tactic.Certify.Once

open Lean Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.EmitC

/-- The final expression determines the proposed certificate. An absent helper index
keeps the symbol available for the existing linker. -/
inductive PublicationKind where
  | helper (fn : Name) (index : Option Nat)
  | push (item array : Name)
  | pack

/-- A candidate initializer and the static roots it needs in the shared world. -/
structure PublicationNode where
  index : Nat
  name : Name
  statics : Array (Name × String)
  kind : PublicationKind

private def pushInputs? (body : Code .impure) : Option PublicationKind := do
  let .let item (.let array (.inc x _ _ true (.inc y _ _ true (.let call (.return z)) _) _)) :=
    body | none
  let .fap a args := item.value | none
  let .fap b params := array.value | none
  let .fap fn #[.erased, .fvar u, .fvar v] := call.value | none
  guard (args.isEmpty && params.isEmpty && fn == ``Array.push && x == item.fvarId &&
    y == array.fvarId && u == y && v == x && z == call.fvarId)
  return .push a b

private def finalKind? (evaluation : Evaluation) :
    Code .impure → Option PublicationKind
  | .let d (.return x) => do
    guard (d.fvarId == x)
    match d.value with
    | .ctor info _ => guard (!info.isScalar); return .pack
    | .fap fn args =>
      guard (!args.isEmpty && fn != ``Array.push)
      return .helper fn (evaluation.definitions.findIdx? (·.declaration.name == fn))
    | _ => none
  | .let d tail =>
    match d.value with
    | .ctor .. | .lit (.nat _) | .erased => finalKind? evaluation tail
    | .fap _ args => if args.isEmpty then finalKind? evaluation tail else none
    | _ => none
  | .inc _ _ _ true tail _ => finalKind? evaluation tail
  | _ => none

/-- Return the nodes from the first leaf to the last published cell. No closed term
may occur twice along the path. Multiple reads, scalar cells, cycles, missing bodies
and unsupported control flow give no path. -/
def publicationPath? (evaluation : Evaluation) (body : Code .impure) :
    Option (List PublicationNode) := do
  let [read] := codeReads evaluation.functions body | none
  let nodes ← visit evaluation.definitions.length read []
  let first :: rest := nodes | none
  -- This proof starts with a fresh object and needs an empty static array.
  -- Leave ordinary constructor-only publications to the cheaper single-stage rule.
  let isPush := fun (n : PublicationNode) => match n.kind with | .push .. => true | _ => false
  guard (!isPush first && rest.any isPush)
  guard (rest.all fun n => match n.kind with | .helper .. => false | _ => true)
  return nodes
where
  visit (fuel : Nat) (read : Read)
      (nodes : List PublicationNode) : Option (List PublicationNode) := do
    let fuel + 1 := fuel | none
    guard (read.once == OnceHeaderClight.onceName && !nodes.any (·.name == read.name))
    let index ← evaluation.definitions.findIdx? (·.declaration.name == read.name)
    let some code := WarmModule.codeAt evaluation index | none
    let statics := Statics.staticReads evaluation.functions code
    let cells := codeReads evaluation.functions code
    let kind ← pushInputs? code <|> finalKind? evaluation code
    let node : PublicationNode := { index, name := read.name, statics, kind }
    match cells with
    | [] => return node :: nodes
    | [next] => visit fuel next (node :: nodes)
    | _ => none

end CertiLean.Tactic.Certify.Once

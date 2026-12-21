/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.WarmModule

/-!
# Dependency order for a graph of object initializers

Start with the cell read by the caller and order the cells its initializers read, each
after the cells it reads. This is a search procedure. The generator checks each member,
read and table at the program that emitted the initializer.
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

/-- A candidate initializer, the static roots it needs in the shared world and the once
cells it reads. -/
structure PublicationNode where
  index : Nat
  name : Name
  statics : Array (Name × String)
  cells : List Name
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

/-- The node of the cell `name`: its initializer, statics, cells and final expression. -/
private def node? (evaluation : Evaluation) (name : Name) : Option PublicationNode := do
  let index ← evaluation.definitions.findIdx? (·.declaration.name == name)
  let some code := WarmModule.codeAt evaluation index | none
  let reads := codeReads evaluation.functions code
  guard (reads.all (·.once == OnceHeaderClight.onceName))
  let kind ← pushInputs? code <|> finalKind? evaluation code
  return { index, name, statics := Statics.staticReads evaluation.functions code,
           cells := (reads.map (·.name)).eraseDups, kind }

/-- The array cell of a push that reads its array from a cell. -/
private def arrayCell? (n : PublicationNode) : Option Name :=
  match n.kind with
  | .push _ array => if n.cells.contains array then some array else none
  | _ => none

/-- Return the cells read from the cell of the caller, each after every cell its initializer
reads, ending with that cell. The pushes connected by their arrays form a tree, which is
published as one run of pushes, each after the pushes it reads, once every other cell the tree
reads is published. Multiple reads by the caller, scalar cells, cycles, missing bodies,
unsupported control flow and a push whose array cell is not published by a push give no
order. -/
def publicationPath? (evaluation : Evaluation) (body : Code .impure) :
    Option (List PublicationNode) := do
  let [read] := codeReads evaluation.functions body | none
  guard (read.once == OnceHeaderClight.onceName)
  let fuel := evaluation.definitions.length
  let nodes ← collect fuel read.name []
  guard (nodes.all fun n => (arrayCell? n).all fun a =>
    nodes.any fun m => m.name == a && m.kind matches .push ..)
  let done ← visit nodes fuel [] read.name []
  return done.reverse
where
  /-- The nodes reachable from `name`, after the nodes `found`. -/
  collect (fuel : Nat) (name : Name) (found : List PublicationNode) :
      Option (List PublicationNode) := do
    let fuel + 1 := fuel | none
    if found.any (·.name == name) then return found
    let n ← node? evaluation name
    n.cells.foldlM (fun found cell => collect fuel cell found) (n :: found)
  /-- The first push of the tree of `n`, following the arrays published by pushes. -/
  root (nodes : List PublicationNode) : Nat → PublicationNode → Name
    | 0, n => n.name
    | fuel + 1, n =>
      match (arrayCell? n).bind fun a => nodes.find? (·.name == a) with
      | some p => root nodes fuel p
      | none => n.name
  /-- The unit of `n`: the tree of a push, or the cell itself otherwise. -/
  unit (nodes : List PublicationNode) (fuel : Nat) (n : PublicationNode) : Name :=
    if n.kind matches .push .. then root nodes fuel n else n.name
  /-- Place `m` after the members of its unit that it reads, latest first. -/
  sort (members : List PublicationNode) : Nat → List Name → List PublicationNode →
      PublicationNode → Option (List PublicationNode)
    | 0, _, _, _ => none
    | fuel + 1, pending, done, m => do
      if done.any (·.name == m.name) then return done
      guard (!pending.contains m.name)
      let done ← (m.cells.filterMap fun c => members.find? (·.name == c)).foldlM
        (sort members fuel (m.name :: pending)) done
      return m :: done
  /-- Place the unit of `name` after the nodes `done`, latest first: every unit its members read
  outside it, then its members with `name` last. -/
  visit (nodes : List PublicationNode) (fuel : Nat) (pending : List Name) (name : Name)
      (done : List PublicationNode) : Option (List PublicationNode) := do
    let next + 1 := fuel | none
    if done.any (·.name == name) then return done
    let entry ← nodes.find? (·.name == name)
    let u := unit nodes fuel entry
    guard (!pending.contains u)
    let members := nodes.filter fun n => unit nodes fuel n == u
    let order ← (members.filter (·.name != name) ++ [entry]).foldlM (sort members fuel []) []
    let done ← order.foldlM (fun done m =>
      (m.cells.filter fun c => !members.any (·.name == c)).foldlM
        (fun done c => visit nodes next (u :: pending) c done) done) done
    return order ++ done

/-- The helper of the publication order `nodes` that the evaluation does not define, when
every node that calls such a helper calls the same one: one linked body serves them all. -/
def missingHelper? (nodes : List PublicationNode) : Option Name :=
  let helpers := nodes.filterMap fun n => match n.kind with | .helper fn none => some fn | _ => none
  match helpers.eraseDups with
  | [fn] => some fn
  | _ => none

end CertiLean.Tactic.Certify.Once

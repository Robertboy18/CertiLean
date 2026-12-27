/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Array.Publication

/-!
# Dependency order for a graph of object initializers

Start with the cells and the globals read by the caller and order those that their initializers
read, each after what it reads. A once cell is published at its first read; the global of an
ordinary constant is assigned by the module initializer. This is a search procedure. The generator checks each member,
read and table at the program that emitted the initializer.
-/

public meta section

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
  | forward
  | replicate

/-- A candidate initializer, the static roots it needs in the shared world, the once cells it
reads and the globals it reads that the module initializer assigns, with their C names. `symbol?`
is the C name of the global of the node itself, for a constant that is not a once cell. -/
structure PublicationNode where
  index : Nat
  name : Name
  statics : Array (Name × String)
  cells : List Name
  globals : List (Name × String) := []
  symbol? : Option String := none
  kind : PublicationKind

/-- The cells and the globals that the initializer of the node reads. -/
def PublicationNode.reads (n : PublicationNode) : List Name := n.cells ++ n.globals.map (·.1)

private def pushInputs? (body : Code .impure) : Option PublicationKind := do
  let .let item (.let array (.inc x _ _ true (.inc y _ _ true (.let call (.return z)) _) _)) :=
    body | none
  let .fap a args := item.value | none
  let .fap b params := array.value | none
  let .fap fn #[.erased, .fvar u, .fvar v] := call.value | none
  guard (args.isEmpty && params.isEmpty && fn == ``Array.push && x == item.fvarId &&
    y == array.fvarId && u == y && v == x && z == call.fvarId)
  return .push a b

/-- Whether `code` writes scalar fields of `x` only, then returns `x`. -/
private def fills (x : FVarId) : Code .impure → Bool
  | .sset y _ _ _ _ tail _ => x == y && fills x tail
  | .return y => x == y
  | _ => false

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
    | .ctor info _ =>
      if !info.isScalar && fills d.fvarId tail then some .pack else finalKind? evaluation tail
    | .lit (.str _) => none
    | .lit _ | .erased => finalKind? evaluation tail
    | .fap _ args => if args.isEmpty then finalKind? evaluation tail else none
    | _ => none
  | .inc _ _ _ true tail _ => finalKind? evaluation tail
  | _ => none

/-- Whether `code` only reads constants and returns one of them (`seen`). -/
private def forwards (seen : List FVarId) : Code .impure → Bool
  | .let d tail =>
    match d.value with
    | .fap _ args => args.isEmpty && forwards (d.fvarId :: seen) tail
    | .lit (.str _) => false
    | .lit _ | .erased => forwards seen tail
    | _ => false
  | .inc _ _ _ true tail _ => forwards seen tail
  | .return x => seen.contains x
  | _ => false

/-- Whether the emitted global `symbol` points to a ground static of the file. -/
abbrev IsGround := String → Bool

/-- `IsGround` for the file of `evaluation`, whose items are rendered at the first use. -/
def isGround (evaluation : Evaluation) : IsGround :=
  let items := Thunk.mk fun _ => (evaluation.fileUnit Config.lp64).items
  fun symbol =>
    (EmitC.ToClight.pointerGroundValue? items.get (items.get.length + 1) symbol).isSome

/-- The node of `name`, the cell or, at `symbol?`, the global of that C name: its initializer,
statics, cells, globals and final expression. A static with no ground value that the evaluation
defines is a global that the module initializer assigns. -/
def node? (evaluation : Evaluation) (ground : IsGround) (name : Name)
    (symbol? : Option String := none) : Option PublicationNode := do
  let index ← evaluation.definitions.findIdx? (·.declaration.name == name)
  let some code := WarmModule.codeAt evaluation index | none
  let reads := codeReads evaluation.functions code
  guard (reads.all (·.once == OnceHeaderClight.onceName))
  let kind ← match symbol? with
    | none => pushInputs? code <|>
        (if replicates evaluation index then some .replicate else none) <|>
        finalKind? evaluation code
    | some _ => finalKind? evaluation code <|> (if forwards [] code then some .forward else none)
  let (globals, statics) := (Statics.staticReads evaluation.functions code).partition
    fun (name, symbol) => evaluation.definitions.any (·.declaration.name == name) && !ground symbol
  return { index, name, statics, globals := globals.toList, symbol?,
           cells := (reads.map (·.name)).eraseDups, kind }

/-- The array cell of a push that reads its array from a cell. -/
private def arrayCell? (n : PublicationNode) : Option Name :=
  match n.kind with
  | .push _ array => if n.cells.contains array then some array else none
  | _ => none

/-- Return the cells and globals that `caller` depends on, each after everything its initializer
reads, ending with the last of those that `caller` reads. The globals come in the order of their
definitions, except that one is moved before a global that reads it (`assignedInOrder` then rejects
the order). The pushes connected by their arrays form a tree, which is
published as one run of pushes, each after the pushes it reads, once every other cell the tree
reads is published. Scalar cells, cycles, missing bodies,
unsupported control flow and a push whose array cell is not published by a push give no
order. -/
def publicationPath? (evaluation : Evaluation) (ground : IsGround) (caller : PublicationNode) :
    Option (List PublicationNode) := do
  let fuel := evaluation.definitions.length
  let nodes ← follow fuel caller []
  guard !nodes.isEmpty
  guard (nodes.all fun n => (arrayCell? n).all fun a =>
    nodes.any fun m => m.name == a && m.kind matches .push ..)
  -- The definitions keep the order in which the module initializer assigns the globals.
  let globals := (nodes.filter (·.symbol?.isSome)).mergeSort (·.index ≤ ·.index)
  let done ← (globals.map (·.name) ++ caller.reads).foldlM
    (fun done name => visit nodes fuel [] name done) []
  return done.reverse
where
  /-- The nodes that `n` reads, directly or not, after the nodes `found`. -/
  follow (fuel : Nat) (n : PublicationNode) (found : List PublicationNode) :
      Option (List PublicationNode) := do
    let fuel + 1 := fuel | none
    let next := n.cells.map (·, none) ++ n.globals.map fun (name, symbol) => (name, some symbol)
    next.foldlM (init := found) fun found (name, symbol?) => do
      if found.any (·.name == name) then return found
      let n ← node? evaluation ground name symbol?
      follow fuel n (n :: found)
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
      let done ← (m.reads.filterMap fun c => members.find? (·.name == c)).foldlM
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
      (m.reads.filter fun c => !members.any (·.name == c)).foldlM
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

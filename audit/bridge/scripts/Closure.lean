/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import Lean

/-!
# The closure of an export root and where refused constants enter it

`lake env lean --run audit/bridge/scripts/Closure.lean <Module> <Root> <Refused> ...` imports
`<Module>`, computes the constants `<Root>` depends on (the closure of the constants its type and
value name, through `ConstantInfo.getUsedConstantsAsSet`, constructors and recursors of inductive
types included) and prints:

* `closure: <n> constants`;
* for each refused name (`Name` exactly, or `Prefix*` for every constant with that prefix): whether
  the closure reaches it, and one shortest chain `<Root> -> ... -> <refused>` of direct uses;
* `entry: <c> (<k> constants) -> <d>` for every constant `<c>` of the closure whose name does not
  belong to this project (`LeanCodegen`, `Bridge*`, their private names) but that names directly a core constant `<d>`
  that reaches a refused one (the first project constants on the way to the refused ones), with
  the size of `<c>`'s own closure;
* `refused-free: <bool>`: whether the closure reaches no refused constant.

Two options (for the import of a Lean run's proof on top of the statement import),
anywhere after `<Root>`:

* `--minus=<Name>` (repeatable): also print `delta: <n> constants, <k> theorems, <d> definitions,
  <i> inductive types and constructors, <o> other`, the constants of the closure of `<Root>` outside
  the closures of the `<Name>`s (what an import of `<Root>` on top of an import of the `<Name>`s
  must still declare; opaque constants count as definitions), and `delta modules: <m>`, the number
  of modules that declare them;
* `--largest=<k>`: print `largest: <c> <kind> <objects>` for the `<k>` constants of the delta (of
  the whole closure without `--minus`) whose type and value have the most distinct expression
  objects (`Expr.numObjs`, shared subterms counted once), the largest first.

The exit status is 1 when the closure reaches a refused constant, 2 on a usage error, 0 otherwise,
so a gate can call it in fail mode before exporting a proof to Rocq.
-/

open Lean

/-- The constants that `info` names directly (type, value, constructors and recursors). -/
def directUses (env : Environment) (info : ConstantInfo) : Array Name := Id.run do
  let mut set := info.getUsedConstantsAsSet
  if let .inductInfo val := info then
    for c in val.ctors do set := set.insert c
    set := set.insert (mkRecName val.name)
  if let some parent := (match info with | .ctorInfo v => some v.induct | _ => none) then
    set := set.insert parent
  let _ := env
  return set.toArray

/-- Is `name` refused by one of the patterns (`Name` or `Prefix*`)? -/
def refusedBy (patterns : List String) (name : Name) : Option String :=
  let s := name.toString
  patterns.find? fun p =>
    if p.endsWith "*" then s.startsWith (p.dropEnd 1).toString else s == p

/-- Is `name` a constant of Lean's core library (not of this project)? -/
def isCore (name : Name) : Bool :=
  let s := name.toString
  !(s.startsWith "LeanCodegen" || s.startsWith "Bridge" || s.startsWith "_private.LeanCodegen" ||
    s.startsWith "_private.Bridge")

/-- The closure of `roots` through `directUses` (breadth first). -/
def closureOf (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := roots.foldl (fun s r => s.insert r) {}
  let mut queue := roots
  let mut i := 0
  while i < queue.size do
    let c := queue[i]!
    i := i + 1
    if let some info := env.find? c then
      for d in directUses env info do
        unless seen.contains d do
          seen := seen.insert d
          queue := queue.push d
  return seen

/-- The kind of a constant, as the `largest:` lines print it. -/
def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "definition" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor" | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quotient"

def main (args : List String) : IO UInt32 := do
  let module :: rootString :: rest := args
    | IO.eprintln "usage: Closure.lean <Module> <Root> [--minus=<Name>]... [--largest=<k>] <Refused> ..."; return 2
  let minus := rest.filterMap fun a => (a.dropPrefix? "--minus=").map (·.toString.toName)
  let largest := (rest.findSome? fun a => (a.dropPrefix? "--largest=").map (·.toString.toNat!)).getD 0
  let patterns := rest.filter fun a => !a.startsWith "--"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := module.toName }] {}
  let root := rootString.toName
  unless env.contains root do
    IO.eprintln s!"{root} is not in {module}"; return 2
  -- Breadth-first search with the first parent of every constant.
  let mut parent : Std.HashMap Name Name := {}
  let mut uses : Std.HashMap Name (Array Name) := {}
  let mut queue : Array Name := #[root]
  let mut seen : NameSet := NameSet.empty.insert root
  let mut i := 0
  while i < queue.size do
    let c := queue[i]!
    i := i + 1
    let ds := match env.find? c with
      | some info => directUses env info
      | none => #[]
    uses := uses.insert c ds
    for d in ds do
      unless seen.contains d do
        seen := seen.insert d
        parent := parent.insert d c
        queue := queue.push d
  IO.println s!"closure: {queue.size} constants"
  -- Which constants reach a refused one: a fixpoint over the reverse of `uses`.
  let mut reaches : NameSet := {}
  for c in queue do
    if (refusedBy patterns c).isSome then reaches := reaches.insert c
  let mut changed := true
  while changed do
    changed := false
    for c in queue.reverse do
      unless reaches.contains c do
        if (uses.getD c #[]).any reaches.contains then
          reaches := reaches.insert c
          changed := true
  let chain (c : Name) : List Name := Id.run do
    let mut out := [c]
    let mut x := c
    for _ in [0:queue.size] do
      match parent.get? x with
      | some p => out := p :: out; x := p
      | none => break
    return out
  for p in patterns do
    match queue.find? (fun c => refusedBy [p] c |>.isSome) with
    | some c => IO.println s!"refused {p}: reached at {c}, chain {" -> ".intercalate ((chain c).map toString)}"
    | none => IO.println s!"refused {p}: not reached"
  -- The first project constants on the way to a refused constant.
  let closureSize (c : Name) : Nat := Id.run do
    let mut q : Array Name := #[c]
    let mut s : NameSet := NameSet.empty.insert c
    let mut j := 0
    while j < q.size do
      let x := q[j]!
      j := j + 1
      for d in uses.getD x #[] do
        unless s.contains d do
          s := s.insert d
          q := q.push d
    return q.size
  let mut entries := 0
  for c in queue do
    if !isCore c && reaches.contains c then
      for d in uses.getD c #[] do
        if isCore d && reaches.contains d then
          entries := entries + 1
          if entries ≤ 60 then
            IO.println s!"entry: {c} ({closureSize c} constants) -> {d}"
  IO.println s!"entries: {entries}"
  -- The delta against the closures of the `--minus` names, and its largest constants.
  let known := closureOf env minus.toArray
  for m in minus do
    unless env.contains m do IO.eprintln s!"{m} is not in {module}"; return 2
  let delta := queue.filter fun c => !known.contains c
  unless minus.isEmpty do
    let count (p : ConstantInfo → Bool) : Nat :=
      delta.foldl (fun n c => if (env.find? c).any p then n + 1 else n) 0
    let thms := count fun | .thmInfo _ => true | _ => false
    let defs := count fun | .defnInfo _ => true | .opaqueInfo _ => true | _ => false
    let inds := count fun | .inductInfo _ => true | .ctorInfo _ => true | _ => false
    IO.println s!"delta: {delta.size} constants, {thms} theorems, {defs} definitions, {inds} inductive types and constructors, {delta.size - thms - defs - inds} other"
    let mods := delta.foldl (fun (s : NameSet) c =>
      match env.getModuleIdxFor? c with
      | some i => s.insert (env.header.moduleNames[i.toNat]!)
      | none => s) {}
    IO.println s!"delta modules: {mods.size}"
  if largest > 0 then
    let mut sized : Array (Nat × Name × String) := #[]
    for c in delta do
      if let some info := env.find? c then
        let v ← match info.value? (allowOpaque := true) with
          | some e => e.numObjs
          | none => pure 0
        sized := sized.push ((← info.type.numObjs) + v, c, kindOf info)
    let sorted := sized.qsort (fun a b => a.1 > b.1)
    for (n, c, k) in sorted.toList.take largest do
      IO.println s!"largest: {c} {k} {n}"
  let free := !reaches.contains root
  IO.println s!"refused-free: {free}"
  return if free then 0 else 1

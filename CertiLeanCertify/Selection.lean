module

public import CertiLeanCertify.Report

/-! # Selecting rows of a certify report

Selection uses report order. The order in which certify decides the functions can
differ, and a selected function may need the verdict of its implementation.
-/

public meta section

namespace CertiLeanCertify
open Lean

/-- The argument of `--functions` is a path until the driver reads it, then the requested names. -/
inductive Selection (α : Type) where
  | all
  | shard (index count : Nat)
  | functions (file : α)

namespace Selection

/-- Shard numbers start at one. A run accepts only one selection. -/
def parse? (previous : Selection String) (flag value : String) : Option (Selection String) := do
  let .all := previous | none
  if flag == "--functions" then return .functions value
  guard (flag == "--shard")
  let [i, n] := value.splitOn "/" | none
  let some i := i.toNat? | none
  let some n := n.toNat? | none
  guard (0 < i && i ≤ n)
  return .shard i n

/-- Read the requested names before elaborating any code from the input module. -/
def read : Selection String → IO (Option (Selection (Array String)))
  | .all => pure (some .all)
  | .shard i n => pure (some (.shard i n))
  | .functions file => do
    try
      let names := (← IO.FS.lines file).map (·.trimAscii.toString) |>.filter (!·.isEmpty)
      if names.isEmpty then
        IO.eprintln "certify: --functions: empty list"
        return none
      return some (.functions names)
    catch e =>
      IO.eprintln s!"certify: --functions: {e}"
      return none

/-- Add explicitly requested compiler bodies to the candidates for ordinary verdicts.
Keep every spelling match so that `resolve` can reject ambiguous names. An implementation
already reported under a safe name stays with that entry. -/
def withHelpers (requested : Array String) (env : Environment) (scope : Blockers.Scope)
    (functions : Array Name) : Array Name :=
  let keys := Std.HashSet.ofArray requested
  let helpers := (unreportedAuxiliaries env scope functions).filter fun name =>
    keys.contains (toString name) || keys.contains (nameText name)
  if helpers.isEmpty then functions else (functions ++ helpers).qsort nameLt

/-- Select from the sorted names. Two names can have the same `toString`. Accept
the escaped spelling of the plain report, and reject ambiguous spellings. -/
def resolve (selection : Selection (Array String)) (names : Array Name) :
    IO (Option (Name → Bool)) := do
  let mut chosen : NameSet := {}
  match selection with
  | .all => return some (fun _ => true)
  | .shard i n =>
    for name in names, j in [:names.size] do
      if j % n == i - 1 then chosen := chosen.insert name
  | .functions requested =>
    let mut index : Std.HashMap String (Option Name) := {}
    for name in names do
      for key in [nameText name, toString name] do
        let unique := index.getD key (some name) == some name
        index := index.insert key (if unique then some name else none)
    for key in requested do
      match index.get? key with
      | some (some name) => chosen := chosen.insert name
      | other =>
        let reason := if other.isNone then "unknown" else "ambiguous"
        IO.eprintln s!"certify: --functions: {reason} function {printable key}"
        return none
  return some chosen.contains

/-- The number of the functions `names` of a module and a digest of these names in report order: 64 bits
FNV-1a over the components of each name, a string after its number of bytes and a number between `n` and
`;`, with a line break after each name. So names that only print the same have different digests. All
shards of a module have the same, and `scripts/join_shards.py` computes the digest again from the rows
that it joins, so shards of two builds with different functions do not join. -/
def roster (names : Array Name) : Json :=
  let text (name : Name) := String.join (name.components.map fun
    | .str _ part => s!"{part.utf8ByteSize}:{part}"
    | .num _ part => s!"n{part};"
    | .anonymous => "") ++ "\n"
  let digest := names.foldl (init := (0xcbf29ce484222325 : UInt64)) fun digest name =>
    (text name).toUTF8.foldl (init := digest) fun digest byte =>
      (digest ^^^ byte.toUInt64) * 0x100000001b3
  Json.mkObj [("number", names.size), ("digest", toString digest)]

/-- Keep the targets required by `replaceImplemented`, even if those targets
will have no rows in this selection. Retain the original relative order. -/
def inputs (env : Environment) (names : Array Name) (selected : Name → Bool) : Array Name :=
  let targets := names.foldl (init := ({} : NameSet)) fun acc name =>
    if selected name then acc.insert (implementationOf env name) else acc
  names.filter fun name => selected name || targets.contains name

end Selection
end CertiLeanCertify
